# Numerical exploration (Round 01)

These are the actual numerical search algorithms used in §§9–10, with local temporary paths changed to relative paths, and the fan module imported normally. They are distinct from the exact verifier. No numerical rejection establishes a general impossibility.

Requirements: Python 3, NumPy, SciPy, Shapely 2.x.

Run in this directory:
```sh
python fan_models.py 3 4
OPENBLAS_NUM_THREADS=1 python fan_solve.py 3 4
python completed.py
```

The first command creates intermediate fan3.npy and fan4.npy arrays, which are not committed. Only load files that you generated yourself (NumPy pickled object arrays). Search outcomes, including attained residuals, are in ROUND-01.md. Floating optimizers and geometry libraries can produce version-dependent results.
