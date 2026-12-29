"""Typeset the paper locally with pdfLaTeX. No shell escape or downloads."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
root = here.parent


def build():
    work = root/'tmp/pdfs'
    work.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='typeset-',dir=work) as name:
        temp = Path(name)
        env = dict(os.environ,SOURCE_DATE_EPOCH='1798502400',FORCE_SOURCE_DATE='1',
                   TEXMFVAR=str(temp/'texmf-var'),TEXMFCONFIG=str(temp/'texmf-config'),
                   TEXMFHOME=str(temp/'texmf-home'))
        for i in range(3):
            p = subprocess.run(['pdflatex','-no-shell-escape','-interaction=nonstopmode',
                                '-file-line-error','-halt-on-error','-output-directory='+str(temp),
                                'admission.tex'],cwd=here,env=env,capture_output=True,text=True)
            if p.returncode:
                raise SystemExit((p.stdout+p.stderr)[-2500:])
        log = (temp/'admission.log').read_text(errors='replace')
        bad = re.findall(r'^(?:.*Warning:|Overfull|Underfull|Missing character|! |.*undefined references).*$',log,re.M)
        if bad:
            raise SystemExit('\n'.join(bad))
        summary = re.search(r'Output written on [\s\S]*?(\(\d+ pages?, \d+ bytes\)\.)',log.replace('\n',''))
        print('Output written on WORK/admission.pdf',summary.group(1))
        out = root/'output/pdf'
        out.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(temp/'admission.pdf',out/'admission.pdf')
        print('PASS 3 passes, no warnings, missing glyphs, overfull or underfull boxes')


if __name__=='__main__':
    build()
