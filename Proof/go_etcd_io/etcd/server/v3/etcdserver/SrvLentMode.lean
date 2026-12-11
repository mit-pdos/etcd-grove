/- Lean-first (no Rocq counterpart).

**The start mode of P10** (d4-hSC, 2026-12-11; #92 7608759900): `Option (SrvLent GF)`, `none` at a plain start and
`some L` at a lent (crash-mode) first start, `L` holding what code keeps of a lent start that the plain rows do not
name: the stop image's directory row `L.RD` and the snapshot install's ticket `L.Tk i J ai`, at the current backend's
inode `i`, the directory `J` of code's share of its path and the applied index `ai`. Shared by piece 1 (`SnapOwnL.lean`:
the rows at the mode) and piece 2 (`applySnapshot.specSnapM`/`applyAll.specSnapM` at the mode; the member's ticket
`srvLiveTkS`, `SnapLiveDefs.lean`). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- **What code keeps at a lent first start beyond the plain rows** (see the file header). -/
structure SrvLent (GF : BundledGFunctors) where
  RD : IProp GF
  Tk : Fs.Ino → Fs.Ino → w64 → IProp GF

/-- The ticket is monotone in the applied index (what `srvSnapOwnL_mono` needs at a lent start). -/
def SrvLent.TkMono {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] (L : SrvLent GF) : Prop :=
  ∀ (i J : Fs.Ino) (a a' : w64), uint.Z a ≤ uint.Z a' → L.Tk i J a ⊢ L.Tk i J a'

/-- `SrvLent.TkMono` at the mode (trivial at `none`). -/
def SrvLent.monoOpt {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] :
    Option (SrvLent GF) → Prop
  | none => True
  | some L => L.TkMono

end EtcdGrove
end Perennial
