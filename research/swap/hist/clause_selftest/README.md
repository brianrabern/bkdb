# Clause self-test (differential test of the nogood clauses of `hist.py`)

Written by referee agent 7 (2026-12-19, `../../agents/referee/REPORT7_NOGOODS.md`; its raw scratch is in
`../../agents/referee/ref7/`), moved here with relative paths. It is the only test of the clauses themselves: the
other self-tests check that the witness-side functions do not report on true partitions.

Method: graphs that are not 8-colourable, all their size-maximum σ-minimum partitions by exhaustive search
(`enum.cpp`), a one-moment model with variables only, a witness = a true configuration after 1–4 random changes;
every clause `hist.py` derives from the witness must be true on the true configuration it came from and on other
true partitions of the same graph. A clause that a true configuration falsifies is an unsound clause.

    g++ -O2 -o enum enum.cpp
    python3 drive.py <first seed> <number of seeds> <seconds> <tag>      # exit 1 if any clause is falsified
    HIST_VM=2 REUSE=1 python3 drive.py 60000 2000 230 vm2                # depth 2, caches shared across witnesses

Not exercised: more than one moment, the model's own constraints, cycle states, tie depth above 1, the catalogue
and K6 cuts. Zero falsified clauses is evidence, not a proof.
