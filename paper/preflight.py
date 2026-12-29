"""Check the built PDF and optionally write inspection PNGs inside tmp/."""
import argparse
from collections import Counter
import hashlib
import re
from importlib.metadata import version
from pathlib import Path

from pypdf import PdfReader
import pypdfium2 as pdfium
from PIL import Image, ImageChops


def require(t,why):
    if not t:
        raise ValueError(why)


def inspect(png):
    home = Path(__file__).resolve().parents[1]
    src = home/'output/pdf/admission.pdf'
    if png:
        out = home/'tmp/pdfs/pages'
        out.mkdir(exist_ok=True,parents=True)
    print('PDF',hashlib.sha256(src.read_bytes()).hexdigest())
    print([(k,version(k)) for k in ['pypdf','pypdfium2','Pillow']])
    pdf = PdfReader(src,strict=True)
    require(not pdf.is_encrypted and pdf.metadata.title=='Exact deterministic admission with replenishment',
            'format or title')
    byline = 'AI-authored by OpenAI Codex'
    require(pdf.metadata.author == byline, 'AI disclosure in metadata')
    doc = pdfium.PdfDocument(src)
    require(len(doc)==len(pdf.pages),'inconsistent page count')
    ref = pdf.named_destinations
    bound = len(doc)
    faces = set()
    links = Counter()
    urls = set()
    thumbs = []
    body = []
    for i,(pg,pp) in enumerate(zip(pdf.pages,doc,strict=True)):
        w,h = pp.get_size()
        require(594<w<596 and 841<h<843,'expected A4')
        with_text = pp.get_textpage()
        s = with_text.get_text_range()
        body.append(s)
        with_text.close()
        require('??' not in s and '\ufffd' not in s and len(s)>100,'missing text or unresolved refs')
        for fn,f in pg['/Resources']['/Font'].get_object().items():
            font = f.get_object()
            desc = font['/FontDescriptor']
            require(any(k in desc for k in ['/FontFile','/FontFile2','/FontFile3']),'unembedded font')
            faces.add(font['/BaseFont'])
        for handle in pg.get('/Annots',[]):
            a = handle.get_object()
            require(a['/Subtype']=='/Link','unexpected annotation')
            x,y,u,v = map(float,a['/Rect'])
            require(0<=x<=u<=w and 0<=y<=v<=h,'off-page link')
            action = a['/A']
            kind = action['/S']
            links[kind] += 1
            if kind=='/GoTo':
                dst = ref[action['/D']]
                require(0<=pdf.get_destination_page_number(dst)<bound,'unresolved link')
            else:
                require(kind=='/URI' and action['/URI'].startswith('https://'),'unexpected action')
                urls.add(str(action['/URI']))
        bitmap = pp.render(scale=1.60)
        im = bitmap.to_pil().convert('RGB')
        bitmap.close()
        box = ImageChops.difference(im,Image.new('RGB',im.size,'white')).getbbox()
        l,t,r,b = box
        require(l>=60 and t>=25 and im.width-r>=60 and im.height-b>=25,'ink near page edge')
        if png:
            im.save(out/f'{i+1:02}.png')
            thumb = im.copy()
            thumb.thumbnail((345,488))
            thumbs.append(thumb)
        print(f'page {i+1:02}','chars',len(s),'ink_px',box)
        pp.close()
    if png:
        for start in range(0,len(thumbs),9):
            sheet = Image.new('RGB',(3*356,3*500),'#c9d2d8')
            for j,im in enumerate(thumbs[start:start+9]):
                sheet.paste(im,(6+(j%3)*356,6+(j//3)*500))
            sheet.save(out/f'overview{start//9+1}.png')
    plain = ' '.join(' '.join(body).split())
    require(byline in body[0] and plain.count(byline) >= 2, 'AI byline or disclosure absent')
    require('AI-assisted' not in plain and 'R15-II' not in plain, 'stale attribution')
    expected = set(re.findall(r'\\artref\{(https://[^}]+)\}','\n'.join(p.read_text() for p in (home/'paper').glob('*.tex'))))
    require(urls==expected and len(expected)>0,'external URI differs from source')
    print('links',dict(links),'distinct external URLs',len(urls),'embedded fonts',len(faces),'pages',len(doc))
    print('PASS structure, text presence, link targets, font embedding, rendered bounds')
    doc.close()


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--png',action='store_true',help='keep page PNGs for visual review')
    inspect(p.parse_args().png)
