/- Lean-first (no Rocq counterpart).

**The open's input at the real data store, keeping code's row state** (#92, d4-hSC helper bopen, 2026-12-10): the first
start's backend open (`BtFData.hOpen`) lends the body's half of the claim on `member/snap/db` and the file it names
(`BtFOpenC.btfOpenGlue`), which needs code's row state `x` (its half of `γdr`) tied to the claim the open's rows carry
(`hx : x.2.2.1 = some (jm, cm, some (J, h0))`). `btfFx` (`BtFDataDefs.lean`) hides `x` inside `dataCodeFo` while its
rows `R` cannot see it, so the instance's `Fx` is `btfFxR`, which keeps `x` and passes it to the rows, as `btfFx0`
does (agreed with the d4-hSC lead and btfs, 2026-12-10):
* `dataCodeFoR`: `dataCodeFo` with the row state free;
* `btfFxR`: the open's input over rows `R dc x d` at code's row state;
* `dataCodeFx_oR` (code's side after the snapshot step drops touch-only and its rows), `btfFxR_pre` (`hPre`).

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFDataDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Iris.ProofMode
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **Code's side at the open's input, at code's row state `x`** (`dataCodeFo` with `x` free, so that the open's rows
can be stated at the row `γdr` names; D30, #92 7611183093: some share of the call permission). -/
def dataCodeFoR (c : DataN) (g : DataG) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) : IProp GF :=
  iprop(ghostVar g.γa (1 : Qp).half d ∗
    ∃ (jd J i0 : Fs.Ino), dataView g (.first, J, i0) ∗ Fs.osPathS c.R c.dd (DFrac.own 1) jd ∗
      (∃ q : Qp, Fs.osCallPerm (Fs.callKey c.R c.dd) q) ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ∗
      ⌜x.1 = jd⌝ ∗ ghostVar g.γdr (1 : Qp).half x)

/-- **The open's input** (the instance's `S.Fx`), at the data state `d`: the store, code's side at `first` at its row
state `x`, nothing pending and the pre-image tie, the open's rows `R` at `x`, and (D18, the d4-hSC lead's (a), 2026-12-10) the member's
persistent fact at some WAL-store names (`memberInvX`; producers hold `Pm`, `memberInvXs_x`): a create at `d.db = none`
moves the lifecycle `absent → stage ∅` at its commit, whose other half is the member invariant's; and (as `btfFx`,
hss3's pin threading) code's snapshot pin `dataPin g.γps γk`, which shuts the window at the removal and the open. -/
def btfFxR (R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (dc : DataN) (cl : DataCl GF)
    (g : DataG) (γt : GName) (d : DataAbs) : IProp GF :=
  iprop(isDataStore dc cl g γt ∗ ∃ x : Fs.Ino × DirCl × DataSub × backend.Data, dataCodeFoR dc g d x ∗
    ⌜d.pend = none ∧ (d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D)⌝ ∗ R dc x d ∗
    (∃ (X : WalAbs → IProp GF) (γnm γhw γds : GName), memberInvX X cl dc g γnm γhw γds) ∗
    ∃ γk : GName, dataPin g.γps γk)

/-- (#92 P15 Rk0 route, the lead 2026-12-11; amendment E #92 7616683280) **Code's first payload's input at the
open's data**: past the first start's re-key, the generation's mark shot at non-empty data; or, at the empty data, the
first payload's input `cl.Rk0`, which the open's fresh payload spends (`btfOpenRes`'s `KBfresh`) and which refutes a
removal of a keyed payload (`dataKBLeftU_out`). Go (etcd fork `ffcd2bf6`, `bootstrap.go:76-99`): one `wal.Exist` per run,
the re-key on its `false` branch, the removal and `wal.Discard` on its `true` branch. -/
def btfRkOut (cl : DataCl GF) (g : DataG) (d : DataAbs) : IProp GF :=
  iprop((dataUkShot g ∗ ⌜btfD0 d ≠ ∅⌝) ∨ (⌜btfD0 d = ∅⌝ ∗ cl.Rk0))

instance btfRkOut_timeless (cl : DataCl GF) (g : DataG) (d : DataAbs) : Timeless (btfRkOut (GF := GF) cl g d) := by
  haveI := cl.hRk0t
  unfold btfRkOut; infer_instance

/-- At no backend, the first payload's input. -/
theorem btfRkOut_none (cl : DataCl GF) (g : DataG) (d : DataAbs) (hdb : d.db = none) :
    btfRkOut (GF := GF) cl g d ⊣⊢ cl.Rk0 := by
  have h0 : btfD0 d = ∅ := by simp only [btfD0, hdb, Option.getD_none]
  unfold btfRkOut
  constructor
  · iintro (⟨-, %h⟩ | ⟨-, H⟩)
    · exact absurd h0 h
    · iexact H
  · iintro H; iright; iframe H; ipureintro; exact h0

/-- Code's side after the snapshot step, at its row state, is the open's (touch-only dropped). -/
theorem dataCodeFx_oR (c : DataN) (g : DataG) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) :
    dataCodeFx0 (GF := GF) c g d x ⊢ dataCodeFoR (GF := GF) c g d x := by
  unfold dataCodeFx0 dataCodeFoR
  iintro ⟨Ha, %jd, %J, %i0, Hv, Hp, Hc, Hk, %hx, -, Hr⟩
  iframe Ha
  iexists jd, J, i0
  iframe Hv Hp Hc Hk Hr
  ipureintro; exact hx

/-- `dataCodeFoR` forgets its row state (`dataCodeFo`). -/
theorem dataCodeFoR_o (c : DataN) (g : DataG) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) :
    dataCodeFoR (GF := GF) c g d x ⊢ dataCodeFo (GF := GF) c g d := by
  unfold dataCodeFoR dataCodeFo
  iintro ⟨Ha, %jd, %J, %i0, Hv, Hp, Hc, Hk, %hx, Hr⟩
  iframe Ha
  iexists jd, J, i0
  iframe Hv Hp Hc Hk
  iexists x
  iframe Hr
  ipureintro; exact hx

/-- **`hPre`** at `btfFxR`: the pre-image at the open's input. -/
theorem btfFxR_pre (R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF) (dc : DataN)
    (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) :
    btfFxR R dc cl g γt d ⊢ ⌜bkImage.bkPreImage (btfD0 d)⌝ := by
  unfold btfFxR
  iintro ⟨-, %x, -, %h, -, -⟩
  ipureintro
  obtain ⟨-, h | ⟨D, hD, hp⟩⟩ := h
  · simp only [btfD0, h, Option.getD_none]; exact .inl rfl
  · simp only [btfD0, hD, Option.getD_some]; exact hp

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
