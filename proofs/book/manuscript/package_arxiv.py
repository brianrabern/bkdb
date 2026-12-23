"""Check the handout against Appendix C and package the standalone source."""
from pathlib import Path
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

here = Path(__file__).resolve().parent
paper = (here / "paper.tex").read_text(encoding="utf-8")
handout = (here / "paper-skeleton.tex").read_text(encoding="utf-8")
appendix = paper.split(r"\label{sec:skeleton}", 1)[1]


def steps(text):
    return text[text.index(r"\begin{steps}"):text.rindex(r"\end{steps}")]


def key(text):
    return text.split(r"\begin{enumerate}[label=\Alph*.", 1)[1].split(r"\end{enumerate}", 1)[0]


if steps(appendix) != steps(handout):
    raise SystemExit("Appendix C and the handout have different proof steps.")
aux = (here / "paper.aux").read_text(encoding="utf-8")
labels = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}", aux))
resolved = re.sub(r"\\ref\{([^}]+)\}", lambda m: labels[m[1]], key(appendix).replace("~", " "))
if resolved != key(handout):
    raise SystemExit("The handout's lemma references disagree with the compiled paper.")
with ZipFile(here / "bk-arxiv.zip", "w") as archive:
    archive.writestr(ZipInfo("paper.tex"), paper.encode("utf-8"), compress_type=ZIP_DEFLATED)
