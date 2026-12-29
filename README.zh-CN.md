# 允许补给时的确定性在线准入

[英文论文](output/pdf/admission.pdf) · [English](README.md) · [Lean 定理索引](lean/README.md) · [复现说明](REPRODUCE.md)

容量为 $B$ 的库存开始时是满的。每次报价 $p\in[1,D]$，可以当场用一单位库存赚取 $p$，也可以拒绝。补给一次增加一单位，满仓再补会溢出。未来的报价、补给和停止时刻都未知。先知与在线方分别结算库存，面对同一条输入。每个有限前缀都必须满足 $\mathrm{OFF}\le a\,\mathrm{ON}$，收入为零也不例外。

**需要记住多少历史？** 任何全历史确定性策略能够达到的因子，都能由至多 $(B+1)2^{4B^2+B+1}$ 个状态的机器达到。上界只看容量。每个状态有一个门槛、一个补给目标和有货时的购买目标。有货且报价达到门槛就接受，拒绝时状态不变。新机器保留相同竞争保证，逐笔行动可以改变。

## 先运行一个例子

在本目录运行以下命令。使用 Python 3.10 或更高版本即可，无须安装第三方包。

```sh
python3 -B code/play.py data/b5-a5.json 1 1 2 4 fill 1
python3 -B code/reverse.py
python3 -B reproduce.py
```

第一条命令逐行报告动作、更新后的状态编号和余量。

```text
decision state stock
take 1 4
take 2 3
take 3 2
take 5 1
fill 7 2
pass 7 2
```

`fill` 表示单位补给。报价可用 `3/2` 这样的精确有理数。省略全部事件可从标准输入每行读取一条。代数门槛等号的写法见[证书格式](docs/CERTIFICATES.md)。[独立逆向验证器](code/reverse.py)丢弃证明行，仅由真实转移检查整个价格区间和全部前缀。

## 主要结论

用 $A_B(D)$ 表示最小竞争因子，$F_B(a)$ 表示给定因子时的最大价格上限。两者均能取到。

|问题|结论|入口|
|---|---|---|
|边界的算术性质|$F_B$ 有有限个有理函数片段。给定有理 $D$，最优因子的代数次数等于所有有限最优门槛证书中，门槛集合在有理数域上线性张成的最小维数。|论文 §5、[形式定理](lean/Admission/Dimension.lean)|
|四张、上限 6|$A_4(6)$ 是 $X^5+13X^4+65X^3-52X^2-1056X-1392$ 在 3 以上的唯一实根，次数恰为五。14 态表足够。|[策略表](data/b4-D6.json) · [证明](lean/Admission/QuinticExact.lean)|
|五张、因子 5|$F_5(5)=1046900/70577$，该点最优因子恰为 5。任意最优有限设备至少 17 态，22 态足够。|[策略表](data/b5-a5.json) · [证明](lean/Admission/FiveBits.lean)|

最后一例由 $16<17\le22\le32$ 得到**恰需五位**。这五位包含库存和一切需要跨事件保存的可变状态。只读程序、常量、当前输入、临时工作区和实数精确比较的成本另算。最小态数仍在 17 至 22 之间。Python 示例按状态编号执行，精确支持有理数和指定实代数域中的元素。

## 如何核验

- [Lean 4 证明](lean/)覆盖全历史等价、端点算术与两个精确实例。[公开事件接口](lean/Admission/Protocol.lean)把先知位和按时间排列的公开历史分开。
- [Python 程序](code/)检查七份策略、有限反例树和两张正文表。另有可选的求解器重建步骤。通用算法的位复杂度由论文论证。[验证范围](docs/VERIFICATION.md)逐项列明。
- [LaTeX 源码](paper/admission.tex)生成 [21 页英文论文](output/pdf/admission.pdf)。[清单](SHA256SUMS)列出其自身以外的全部交付文件。

## 贡献与引用

**AI-authored by OpenAI Codex。** OpenAI Codex 自主完成数学研究、证明、算法设计、Lean 形式化、软件实现、实验、文献检索、论文写作和审查。尚未经过独立的人类同行评审。

**Project Organizer and Repository Maintainer** — Pengfei Lian (fly-ctrl)（项目组织者与仓库维护者）。参见 [AI 贡献](docs/AI.md)、[前序成果与相关工作](docs/LINEAGE.md)和[验证范围](docs/VERIFICATION.md)。

建议按题名引用（[BibTeX](CITATION.bib)）　*Exact deterministic admission with replenishment*，研究预印本，2026 年 12 月 29 日，[v1.0.0](https://github.com/fly-ctrl/replenishing-admission/releases/tag/v1.0.0)。AI-authored by OpenAI Codex。

## 许可

在依法有权授予的范围内，代码与 Lean 证明采用 MIT，论文、LaTeX、原创图表和文档采用 CC BY 4.0，原创实例及适用的验证数据采用 CC0 1.0。第三方权利另行保留。详见[许可与署名说明](LICENSE.md)。
