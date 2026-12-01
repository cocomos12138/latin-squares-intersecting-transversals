# Verification requirements

The certificate checkers use Python 3.9 or later and its standard library. To replay the Lean parts, use Lean 4.19.0 with its bundled standard library. The Lake manifest lists zero external packages. The optional order-30 search program uses a C++17 compiler. Running the proof checks does not require rebuilding the search program.

The end-to-end formalization uses this same toolchain, bundled Lake, and Python standard library. No additional dependencies were installed. From the repository root, run one of the following commands.

```sh
lake build
python3 general/verify_all.py --python-only
python3 general/verify_all.py --lean /absolute/path/to/lean
```

The Lean checks build the project modules from source in temporary directories. The release includes the proof sources, certificate data and verification output. The same sources can be used with an installation for your platform. [Lean 4.19.0 release](https://github.com/leanprover/lean4/releases/tag/v4.19.0)
