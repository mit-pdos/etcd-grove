/- Lean-first (no Rocq counterpart).

**The data side's shared fields** (#92, the d4-hSC lead's plan of 2026-12-10; etcd-grove-d4 hSC helper btfs): the
open's rows, frames and path rest that `btfDataC`'s parameter `BtFDataP` (`BtFInst.lean`) takes, and the laws on them
that are the instance helper's: `hBEx` (`fileutil.Exist` of the backend path) and `hPath` (the record's path row).
- `btfRowsX dc x d` (inside `P.R`, at code's row state `x`): code's half of the snapshot directory's claim on `db` in `existHalf.law`'s form
  (`existHalfPre`), and the tie the open's answer needs: `db` naming nothing means the open's data `btfD0 d` is empty.
  The open's other inputs (the claim's other half and the update, the open token, the client's laws) are the open's
  helper's, beside it in `P.R`.
- `btfQc0`/`btfQo0`/`btfQk`: `dataFirstOpen0`'s update output `dataFQu0` and frame `dataFQc0`, at the inode the open
  names (`y.2`) and some row state `x` and directory `J`; the path rest is the open's witness `dataFOpenW` and its commit
  invariant as the registry's handle (`bkHandle`), as `dataPathLaw0`'s `dataKeptK` at the restart. The open's helper
  may revise them; `btfDataC_hPath` follows.

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFInst
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFirstOpen
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistHalf

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]

/-- **The open's rows `Exist` reads** (part of `btfDataC`'s `P.R`): code's half of the snapshot directory `J`'s claim on
`db` at `h` (`existHalfPre`, `fileutil.Exist`'s input), `db` naming nothing or a file, and nothing meaning the open's
data is empty (`btfD0 d = ∅`: no backend, or an empty one); the claim the row state `x` names (`member/snap` at `J`
with history `h`), as `btfFxR`'s rows are read at code's row. -/
def btfRowsX (dc : DataN) (x : Fs.Ino × DirCl × DataSub × backend.Data) (d : DataAbs) : IProp GF :=
  iprop(∃ (jm : Fs.Ino) (cm : DirCl) (J : Fs.Ino) (h : Fs.NamesH),
    ⌜x.2.2.1 = some (jm, cm, some (J, h)) ∧ Fs.DirFits dc.dd ∧ (h.cur !! go!"db" = none ∨ ∃ i, h.cur !! go!"db" = some (.file i)) ∧
      (h.cur !! go!"db" = none → btfD0 d = ∅)⌝ ∗
    bootstrapBackend.existHalfPre (config.backendPathOf dc.dd) (.only [go!"db"]) J (1 : Qp).half h)

/-- **The open's update output** (`btfDataC`'s `Qc0`): `dataFQu0` at the inode the outcome names. -/
def btfQc0 (_cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (y : Option (Nat × Nat × Fs.Ino) × Fs.Ino) : IProp GF :=
  iprop(∃ (x : Fs.Ino × DirCl × DataSub × backend.Data) (J : Fs.Ino), dataFQu0 dc cl g γt d x J y.2 (btfD0 d) y)

/-- **The open's frame** (`btfDataC`'s `Qo0`): `dataFQc0` (the witness and code's half of the claim on the backend's
name) at the inode the outcome names. -/
def btfQo0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (y : Option (Nat × Nat × Fs.Ino) × Fs.Ino) : IProp GF :=
  iprop(∃ (x : Fs.Ino × DirCl × DataSub × backend.Data) (J : Fs.Ino), dataFQc0 cfg dc cl g γt d x J y.2 (btfD0 d))

/-- **The path law's rest** (`btfDataC`'s `Qk`): the open's witness and its commit invariant as the registry's handle
at the open's token `g.γfo` (`dataKeptK`'s first-start twin). -/
def btfQk (_cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (i0 : Fs.Ino) : IProp GF :=
  iprop(∃ (x : Fs.Ino × DirCl × DataSub × backend.Data) (J : Fs.Ino),
    dataFOpenW dc cl g γt d x J i0 (btfD0 d) ∗ bkHandle dc cl g (g.γfo, i0))

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]

/-- **`hBEx` at `btfDataC`**: `fileutil.Exist` of the backend path on the open's input, from `existHalf.law` at the
rows `btfRowsX` that `P.R` lends (`hR`); `false` only on an absent `db`, so the open's data is empty. `P.xb` is any
fact that holds (`hxb`; `True` will do: nothing reads it at a found file). -/
theorem btfDataC_hBEx (P : BtFDataP GF) (hEx : bootstrapBackend.existHalf.law (GF := GF) (hG := hG))
    (hR : ∀ dc x d, P.R dc x d ⊢ btfRowsX dc x d ∗ (btfRowsX dc x d -∗ P.R dc x d))
    (hxb : ∀ cfg dc cl g γt d, P.xb cfg dc cl g γt d) :
    ∀ cfg dc cl g γt (d : DataAbs), dc.dd = cfg.DataDir' →
      bootFirstG.backendExist.law cfg ((btfDataC P).Fx cfg dc cl g γt d) ((btfDataC P).D0 cfg dc cl g γt d)
        ((btfDataC P).xb cfg dc cl g γt d) := by
  intro cfg dc cl g γt d hdd
  dsimp only [btfDataC]
  unfold bootFirstG.backendExist.law
  rw [← hdd]
  iintro %Φ ⟨#Hpkg, Hfx⟩ HΦ
  iunfold btfFxR at Hfx
  icases Hfx with ⟨#Hds, %xr, Hc, %hp, HR, Hmi, Hpin⟩
  icases hR dc xr d $$ HR with ⟨Hx, Hback⟩
  iunfold btfRowsX at Hx
  icases Hx with ⟨%jm, %cm, %J, %h, %ht, Hpre⟩
  wp_apply (hEx (config.backendPathOf dc.dd) (.only [go!"db"]) J (1 : Qp).half h) $$ [Hpre] as %x ⟨Hpre, %hx⟩
  · iframe Hpre
  iapply HΦ
  isplitl [Hc Hback Hpre Hmi Hpin]
  · iunfold btfFxR
    iframe Hds
    iexists xr
    iframe Hc Hmi Hpin
    isplitr
    · ipureintro; exact hp
    iapply Hback
    iunfold btfRowsX
    iexists jm, cm, J, h
    iframe Hpre
    ipureintro; exact ht
  ipureintro
  refine ⟨fun hf => ht.2.2.2 (hx hf (config.snapDirOf dc.dd) go!"db" rfl (by unfold NameOk; decide)),
    fun _ => hxb cfg dc cl g γt d⟩

/-- **`hPath` at `btfDataC`** with `Qo0 := btfQo0`, `Qk := btfQk`: the record's path row `bPathQ … srvRowShare J` from
the tag and code's half of the claim in the frame (`dataBPathQ`), the witness and the commit invariant (as `bkHandle`)
beside it (`dataPathLaw0`'s first-start twin). -/
theorem btfDataC_hPath (P : BtFDataP GF) (hQo : P.Qo0 = btfQo0) (hQk : P.Qk = btfQk) :
    ∀ cfg dc cl g γt, dc.dd = cfg.DataDir' →
      ⊢ ∀ (d : DataAbs) (i0 : Fs.Ino), bootPathLaw cfg ((btfDataC P).Qo0 cfg dc cl g γt d) i0
        ((btfDataC P).mf cfg dc cl g γt) ((btfDataC P).Qk cfg dc cl g γt d i0) := by
  intro cfg dc cl g γt hdd
  dsimp only [btfDataC]
  rw [hQo, hQk]
  iintro %d %i0
  iunfold bootPathLaw
  iintro !> %γB %P' %W %Pk Ho #Ht
  simp only [btfMf, dataMd, BModeF.at, BMode.tagOf, openOutM, bootPathRow]
  icases Ho with ⟨#Hci, ⟨%oc, Hq⟩, -⟩
  iunfold btfQo0 at Hq
  icases Hq with ⟨%x, %J, Hq⟩
  iunfold dataFQc0 at Hq
  icases Hq with ⟨Hw, Hn⟩
  imodintro
  isplitl [Hn]
  · iexists J
    iapply dataBPathQ
    iframe Ht Hn
  iunfold btfQk
  iexists x, J
  iframe Hw
  iunfold bkHandle
  iexists γB, P', W γB, Pk γB, cl.IC, cl.Out, g.γfic, g.γfout
  iexact Hci

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
