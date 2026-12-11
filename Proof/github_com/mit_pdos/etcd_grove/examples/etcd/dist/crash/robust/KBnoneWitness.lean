/- Lean-first (no Rocq counterpart).

(hKBnone design, point (4), `/shared/tmp/ps2/s0/kbnone-design.md`; E review #84 7589932522) **A member-wide,
resettable witness of `DataCl.KBnone`.** `P.cl` is fixed for the member, while `wal.Create`'s one-shot `γc` is a run's
(`SrvKN.γc`, allocated at each boot). So the member's client points both its payload and its `.none` witness at the
current run's `γc` through a member-wide pin `γrun` (a ghost variable over the run's `γc` name, in halves):
- `kbRunNone γrun := ∃ γc, ghostVar γrun ½ γc ∗ dghostVar γc (own 1) none` (`DataCl.KBnone`);
- `kbRunC γrun Dl Dc := ∃ k, ghostVar γrun ½ k.γc ∗ srvKBF k Dl Dc` (`DataCl.KBc`).
Proved here: `DataCl.KBpre` at `C := ⟨bkPreImage⟩` (`kbRun_KBpre`, the pins agree, then `srvKBF_KBpre`), the payload's
`KBat`/`KBord` (`kbRunC_at`, `kbRunC_KBord`), the allocation (`kbRun_alloc`), `Create`'s shot (`kbRun_shoot`) and the
reset (`kbRun_reset`: at a durably removed backend, `removeBackendDurably` then `Discard`, etcd fork `ffcd2bf`
`server/etcdserver/bootstrap.go:93-96`, the payload's half and the shot side re-point to a fresh `γc`, giving
`kbRunNone` back). A check of the design's satisfiability, not used by any result yet. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.DataClWitness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section kbrun
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The member's `.none` witness** (`DataCl.KBnone`): the pin's half at the current run's `γc`, unshot. -/
def kbRunNone (γrun : GName) : IProp GF :=
  iprop(∃ γc : GName, ghostVar γrun (1 : Qp).half γc ∗ dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT))

/-- **The member's payload** (`DataCl.KBc`): the pin's other half at the current run `k`, and `srvKBF k`. -/
def kbRunC (γrun : GName) (Dl Dc : Data) : IProp GF :=
  iprop(∃ k : SrvKN GF, ghostVar γrun (1 : Qp).half k.γc ∗ srvKBF k Dl Dc)

/-- **The shot side** (after `wal.Create`'s end): the pin's half at a shot `γc`. -/
def kbRunShot (γrun : GName) : IProp GF :=
  iprop(∃ (γc : GName) (key : SrvOpenKeyT), ghostVar γrun (1 : Qp).half γc ∗
    dghostVar γc DFrac.discard (some key))

/-- **`DataCl.KBpre` at the member-wide witness** (`C := ⟨bkPreImage⟩`): the two halves of the pin agree on the run's
`γc`, so the witness is `srvKBF_KBpre`'s unshot `γc`. -/
theorem kbRun_KBpre (γrun : GName) (D : Data) :
    kbRunC (GF := GF) γrun D D ∗ kbRunNone γrun ⊢ ⌜bkPreImage D⌝ := by
  unfold kbRunC kbRunNone
  iintro ⟨⟨%k, Hp1, HK⟩, ⟨%γc, Hp2, Hc⟩⟩
  ihave %he := ghostVar_agree γrun _ _ _ _ $$ Hp1 Hp2
  subst he
  iapply srvKBF_KBpre k D
  iframe HK Hc

/-- **`DataCl.KBat` at the member's payload** (`srvKBF_at`). -/
theorem kbRunC_at (γrun : GName) (Dl Dc D : Data) (hD : D = Dl ∨ D = Dc) :
    kbRunC (GF := GF) γrun Dl Dc ⊢ kbRunC γrun D D := by
  unfold kbRunC
  iintro ⟨%k, Hp, HK⟩
  iexists k
  iframe Hp
  iapply srvKBF_at k Dl Dc D hD $$ HK

/-- **`DataCl.KBord` at the member's payload** (`srvKBF_KBord`, `idx := uint.nat ∘ metaIdxOf`). -/
theorem kbRunC_KBord (γrun : GName) (Dl Dc : Data) :
    kbRunC (GF := GF) γrun Dl Dc ⊢ ⌜(fun D => uint.nat (metaIdxOf D)) Dl ≤ (fun D => uint.nat (metaIdxOf D)) Dc ∧
      (Robust.dbLive Dl → Robust.dbLive Dc)⌝ := by
  unfold kbRunC
  iintro ⟨%k, -, HK⟩
  iapply srvKBF_KBordCl k Dl Dc $$ HK

/-- **The payload from its run** (the owner's half at the run's `γc`). -/
theorem kbRunC_intro (γrun : GName) (k : SrvKN GF) (Dl Dc : Data) :
    ghostVar (GF := GF) γrun (1 : Qp).half k.γc ∗ srvKBF k Dl Dc ⊢ kbRunC γrun Dl Dc := by
  unfold kbRunC
  iintro ⟨Hp, HK⟩
  iexists k
  iframe Hp HK

/-- **The allocation** (a member's first start): a fresh pin at a fresh `γc`, unshot; the witness, and the owner's
half (the payload's, which the boot puts into `kbRunC` at the run whose `γc` this is). -/
theorem kbRun_alloc :
    ⊢ |==> ∃ γrun γc : GName, kbRunNone (GF := GF) γrun ∗ ghostVar γrun (1 : Qp).half γc := by
  iintro
  imod (dghostVar_alloc (GF := GF) (none : Option SrvOpenKeyT)) with ⟨%γc, Hc⟩
  imod (ghostVar_alloc (GF := GF) γc) with ⟨%γrun, Hp⟩
  icases ghostVar_split γrun γc (1 : Qp).half (1 : Qp).half $$ [Hp] with ⟨Hp1, Hp2⟩
  · rw [Qp.half_add_half]; iexact Hp
  imodintro
  iexists γrun, γc
  unfold kbRunNone
  isplitl [Hp1 Hc]
  · iexists γc
    iframe Hp1 Hc
  · iframe Hp2

/-- **`wal.Create`'s shot** (its end, after `Fsync(pdir)`, wal.go:269): the witness's `γc` is shot at the run's open
key, leaving the shot side. -/
theorem kbRun_shoot (γrun : GName) (key : SrvOpenKeyT) :
    ⊢ kbRunNone (GF := GF) γrun ==∗ kbRunShot γrun := by
  unfold kbRunNone kbRunShot
  iintro ⟨%γc, Hp, Hc⟩
  imod (dghostVar_update (GF := GF) (some key) γc none) $$ Hc with Hc
  imod (dghostVar_persist (GF := GF) γc 1 (some key)) $$ Hc with #Hc
  imodintro
  iexists γc, key
  iframe Hp Hc

/-- **The reset** (`removeBackendDurably`, then `Discard`: bootstrap.go:93-96): at a durably removed backend (the
payload at `∅`), the payload's half and the shot side re-point the pin to a fresh `γc`, unshot: the witness comes back,
with the owner's half at the new `γc` (for the next run's payload, `kbRunC_intro`). -/
theorem kbRun_reset (γrun : GName) :
    ⊢ kbRunC (GF := GF) γrun ∅ ∅ -∗ kbRunShot γrun ==∗
      ∃ γc' : GName, kbRunNone γrun ∗ ghostVar γrun (1 : Qp).half γc' := by
  unfold kbRunC kbRunShot kbRunNone
  iintro ⟨%k, Hp1, -⟩ ⟨%γc, %key, Hp2, -⟩
  imod (dghostVar_alloc (GF := GF) (none : Option SrvOpenKeyT)) with ⟨%γc', Hc⟩
  imod (ghostVar_update_halves (GF := GF) γc' γrun k.γc γc) $$ Hp1 Hp2 with ⟨Hp1, Hp2⟩
  imodintro
  iexists γc'
  isplitl [Hp1 Hc]
  · iexists γc'
    iframe Hp1 Hc
  · iframe Hp2

/-- **The owner's side** (`DataClF.KBown`): the pin's other half at the current run's `γc`, for the next run's payload
(`kbRunC_intro`). -/
def kbRunOwn (γrun : GName) : IProp GF := iprop(∃ γc : GName, ghostVar γrun (1 : Qp).half γc)

/-- (local: `crashK.bkImgAny_timeless` is not imported here) -/
instance kbRun_bkImgAny_timeless (γ : SrvRaft) (ρ : ReqNames) (D : Data) : Timeless (bkImgAny (GF := GF) γ ρ D) := by
  unfold bkImgAny bkImg confRowW; infer_instance

instance kbRunC_timeless (γrun : GName) (Dl Dc : Data) : Timeless (kbRunC (GF := GF) γrun Dl Dc) := by
  unfold kbRunC srvKBF srvKB bkPayload; infer_instance

/-- **The reset from the owner's half** (`DataClF.KBreset`; E #84 7590866513): the owner's half and the shot side re-point
the pin to a fresh unshot `γc`, the owner's half kept at it. -/
theorem kbRun_resetO (γrun : GName) :
    ⊢ kbRunOwn (GF := GF) γrun ∗ kbRunShot γrun -∗ |==> (kbRunNone γrun ∗ kbRunOwn γrun) := by
  unfold kbRunShot kbRunNone kbRunOwn
  iintro ⟨⟨%γc0, Hp1⟩, ⟨%γc, %key, Hp2, -⟩⟩
  imod (dghostVar_alloc (GF := GF) (none : Option SrvOpenKeyT)) with ⟨%γc', Hc⟩
  imod (ghostVar_update_halves (GF := GF) γc' γrun γc0 γc) $$ Hp1 Hp2 with ⟨Hp1, Hp2⟩
  imodintro
  isplitl [Hp1 Hc]
  · iexists γc'
    iframe Hp1 Hc
  · iexists γc'
    iframe Hp2

/-- **The payload dropped keeps the owner's half** (`DataCl.KBdrop`). -/
theorem kbRun_drop (γrun : GName) (Dl Dc : Data) : kbRunC (GF := GF) γrun Dl Dc ⊢ kbRunOwn γrun := by
  unfold kbRunC kbRunOwn
  iintro ⟨%k, Hp, -⟩
  iexists k.γc
  iexact Hp

/-- `kbRun_alloc` at `DataClF.KBalloc`'s form. -/
theorem kbRun_allocO : ⊢ |==> ∃ γrun : GName, kbRunNone (GF := GF) γrun ∗ kbRunOwn γrun := by
  imod (kbRun_alloc (GF := GF)) with ⟨%γrun, %γc, Hn, Ho⟩
  imodintro
  iexists γrun
  iframe Hn
  unfold kbRunOwn
  iexists γc
  iexact Ho

/-- **The member's data client family** (`DataClF`, hKBnone (C′)): the payload `kbRunC` and the witnesses `kbRunNone`,
`kbRunShot`, `kbRunOwn` at a lineage `γrun`, the index `metaIdxOf`, the pre-`wal.Create` class `bkPreImage`; the image
certificate and the open's certificate and output are the caller's. Every field proved: S0's satisfiability witness of
the family's laws (`KBpre`, `KBreset`, `KBshoot`, `KBalloc`). -/
def kbRunClF (imgC : w64 → Data → IProp GF) (hImgT : ∀ i D, Timeless (imgC i D)) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) : etcd_dist.Robust.DataClF GF where
  KBc := kbRunC
  imgC := imgC
  idx := fun D => uint.nat (metaIdxOf D)
  hKBt := fun γ Dl Dc => kbRunC_timeless γ Dl Dc
  hImgT := hImgT
  KBat := fun γ Dl Dc D hD => kbRunC_at γ Dl Dc D hD
  C := ⟨bkPreImage⟩
  IC := IC
  Out := Out
  KBord := fun γ Dl Dc => kbRunC_KBord γ Dl Dc
  KBnone := kbRunNone
  KBpre := fun γ D => kbRun_KBpre γ D
  KBshot := kbRunShot
  KBown := kbRunOwn
  hKOt := fun γ => by unfold kbRunOwn; infer_instance
  hKNt := fun γ => by unfold kbRunNone; infer_instance
  hKSt := fun γ => by unfold kbRunShot; infer_instance
  KBdrop := fun γ Dl Dc => kbRun_drop γ Dl Dc
  KBreset := fun γ => Iris.BI.wand_entails (kbRun_resetO γ)
  -- (#92 KBshoot) `wal.Create`'s shot at any key (the payload's image arm reads only that `γc` is shot)
  KBshoot := fun γ => Iris.BI.wand_entails (kbRun_shoot γ default)
  KBalloc := kbRun_allocO

end kbrun

end bkImage
end EtcdGrove
end Perennial
