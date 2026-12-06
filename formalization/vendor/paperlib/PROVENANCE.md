# PaperLib source lock

The five Lean files under `PaperLib/` are unmodified files from Google DeepMind's
`formal-papers` commit `91adefe6461210c45db016e24d90cbff62062886`. This is the
complete PaperLib-only import closure of `AffineBezout` and `IsolatedZeroJacobian`.
The source uses the upstream [Apache 2.0 license](LICENSE). The two entry points
and their dependency boundary are recorded in the [formalization guide](../../README.md).
[Pinned upstream tree](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886/PaperLib)

Each local file, including `LICENSE`, was matched to its Git blob ID at that
commit. `SHA256SUMS` locks the same six files for offline verification by
`replay.sh`. The original Lake manifest and toolchain of this project are
unchanged. The source slice does not import either of the upstream workspace's
`cslib` packages.
