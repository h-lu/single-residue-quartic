# Owner's positive-clock and radial-graph source slice

These five Lean files are copied byte-for-byte from Haibo Lu's
[`hilbert-numbers-quartic-lower-bound` repository](https://github.com/h-lu/hilbert-numbers-quartic-lower-bound/tree/73b99b9b0e9de810eb5eb2ce2385637cd2f86519/formalization)
at commit `73b99b9b0e9de810eb5eb2ce2385637cd2f86519`. This is the same
quartic dependency pinned by the owner's Waterdrop formalization at
`84dbbc8072c30252596b8d3a39df5134a856314b`. The five files use the
already locked Lean/Mathlib/TauCeti packages. No external Lake dependency
or owner working tree is added to the search path.

| Local file | Path at the pinned commit | Git blob |
| --- | --- | --- |
| `PlanarDynamics/PositiveClock.lean` | `formalization/lean/PlanarDynamics/PositiveClock.lean` | `61ca486dd5a500d6e00de5727a29786bcf92b7ce` |
| `PlanarDynamics/SphereComponents.lean` | `formalization/lean/PlanarDynamics/SphereComponents.lean` | `8e301c546d71dd5e035217cd278fbc1e042765ce` |
| `PlanarDynamics/RadialGraph.lean` | `formalization/lean/PlanarDynamics/RadialGraph.lean` | `b102ad7e03a3d5b2ecfb6c541c26a971da5c7049` |
| `PlanarDynamics/NestTransport.lean` | `formalization/lean/PlanarDynamics/NestTransport.lean` | `fce801de15abd84d80e4f9456ec613f8aa2bd748` |
| `Probe/AngularLift.lean` | `formalization/probes/Probe/AngularLift.lean` | `206d2faa97d17f64fc494bf7e9243c4f776d249b` |

The original Apache-2.0 `LICENSE` and `LICENSING.md` accompany the
excerpt (the other paths mentioned by the latter are in the upstream
repository, not in this source slice). `SHA256SUMS` locks all files
copied from the owner repository. Only these files and their exact
dependency closure, not the rest of the upstream project, are used.
