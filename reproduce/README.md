# Reproduce the finite evidence

Python 3.13.5 and SymPy 1.14.0 were used for the release replay. Install `requirements.txt` in an isolated environment. No network is needed by the checks themselves. Run from the repository root:

```sh
python -B reproduce/run.py
python -B reproduce/verify_catalog.py .
```

The scripts `check_e01.py` and `check_z01.py` are byte-identical copies of the historical author and independent-review checks. The driver verifies exact stdout equality with the immutable expected logs. The catalog verifier reuses the historical general structure checker with a new entrypoint and verifies NI hashes, roles, declarations, required fields and acyclic hard dependencies. It is not a formal mathematics verifier. The mathematical proof includes the analytic embedding step; exact finite word enumeration alone does not establish arbitrary dimensions or all real parameter values.

Public availability: see [public object map](../provenance/public-availability.json). The public verifier checks the closed public selection and retained exact historical bytes, not private administrative dependency closure. Historical descriptions refer to the frozen candidate.
