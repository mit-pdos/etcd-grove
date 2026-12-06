/-
(G1, 2026-11-28) **The commit point in crash mode**: bbolt's commit update fired through the crash-mode commit
invariant `cmtInvKc` (`InvBackend.lean`, "The crash mode"), whose committed half is bbolt's crash record
`dbCrashKeep` (C-I1). The record lends its half at its version (`dbCrashKeep_take`), bbolt's `Tx.Commit` gives the
data back at the next version, and the record takes it back (`dbCrashKeep_putStep`; `_putSame` on an abort), the
client payload `KB` moved by its step law (`kbStepI`, with the certificate of the new data, K-15; T10's `kbStep.law` without the batch lock's view, which a payload
reading the committed data will add). `batchTx__commit.lean`'s plain commit point, `kvGlue_Tx__Commit_kv`'s
ordinary case, is the model. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

open Classical in
/-- **An ordinary commit point in crash mode** (G1): with the crash-mode commit invariant, the batch lock's half of
`boltState` at `D`, its quarter of the open flag (which rules out the stopped case), the readers' lower bound at
the new data `S` and the arming frame, bbolt's versioned commit update (its commit's pre-version synced mark, B8′,
dropped): on commit the batch lock's half is at `S`,
the record at `S` (its fallback `D` unless the commit kept the data), every registration armed there and the
counter up by one (as `kvGlue_Tx__Commit_kv`'s ordinary case). -/
theorem cmtK_commitAU [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → IProp GF) (gic : GName)
    (γt : GName) (D S : Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F S n)
    (hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns) :
    cmtInvKc γ P W Pk i0 KB IC gic γt ∗ fkRd γ P (S, ⟨∅, W64 0⟩) ∗ bbolt.boltState γ.db (1 : Qp).half D ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ n ∗ certK γ P W Pk F S IC ⊢
      notCrashed -∗ AU <{ ∃∃ (D' : Data) (ν : Nat), bbolt.boltStateV γ.db 1 D' ν }> @ ⊤ \ ↑γ.db.ns, ∅
        <{ ⌜D' = D⌝ ∗ bbolt.boltSynced γ.db ν ∗ bbolt.boltStateV γ.db 1 S (ν + 1),
           COMM notCrashed ∗ bbolt.boltState γ.db (1 : Qp).half S ∗
             dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ (n + 1) }> := by
  iintro ⟨#Hinv, #Hfk, Hs, Hopn, Hi, #Hlb, Hcert⟩ Hnc
  iauintro
  unfold atomic_acc
  iunfold cmtInvKc at Hinv
  icases Hinv with ⟨#Hstep, #Hlaw, -, -, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyK at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, #Hfk0, Hregs, >Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  icases HK with >HK
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V γ.db (1 : Qp).half D).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree γ.db _ _ D Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hfr : ∀ (X : Data) (μ : Nat), bbolt.boltStateV (GF := GF) γ.db 1 X μ ⊣⊢
      bbolt.boltStateV γ.db (1 : Qp).half X μ ∗ bbolt.boltStateV γ.db (1 : Qp).half X μ := by
    intro X μ
    conv => lhs; rw [← Qp.half_add_half 1]
    exact (bbolt.boltStateV_fractional γ.db X μ).fractional _ _
  ihave Hw := (hfr D ν').2 $$ [Hs Hh]
  · iframe Hs Hh
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists D, ν'
  iframe Hw
  isplit
  · -- abort: the halves back, the record whole again
    iintro Hw
    imod Hcl with -
    icases (hfr D ν').1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hh Hhole HK Hregs Hct] with -
    · inext
      ileft
      iunfold cmtBodyK
      ileft
      iexists D, Dl
      iframe HK Hregs Hct
      iframe #
      iapply dbCrashKeep_putSame γ.db i0 Dl D ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hopn Hi Hnc Hcert
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half D).2
    iexists ν'
    iexact Hs
  · -- commit: the halves at `S` (one version up), the record stepped (K-15: by the step law, with the
    -- certificate of `S`), the registrations armed
    iintro ⟨-, -, Hw⟩
    imod Hcl with -
    imod (hA D) $$ [$Hi $Hregs $Hlb] with ⟨Hi, Hregs, #Hlb'⟩
    imod certK_get γ P W Pk F S IC $$ [$Hlaw $Hcert $Hi] with ⟨Hi, #Hic⟩
    icases (hfr S (ν' + 1)).1 $$ Hw with ⟨Hs, Hh⟩
    iunfold kbStepI at Hstep
    icases Hstep with #Hstep
    imod Hstep $$ %Dl %D %S HK Hic with HK
    imod Hclose $$ [Hh Hhole HK Hregs Hct] with -
    · inext
      ileft
      iunfold cmtBodyK
      ileft
      iexists S, (if S = D then Dl else D)
      iframe HK Hregs Hct
      iframe #
      iapply dbCrashKeep_putStep γ.db i0 Dl D S ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hnc Hopn Hi Hlb'
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half S).2
    iexists (ν' + 1)
    iexact Hs

/-- **A no-op commit arms the registrations, in crash mode** (G1; `batchTx__commit.lean`'s `cmt_arm_noop`):
nothing pending, the writer's contents the committed data `C`, so the batch lock's inputs at it arm every
registration there, the counter up by one, the record untouched. The batch lock's half at `C` agrees with the
record's. -/
theorem cmtK_arm_noop [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → IProp GF) (gic : GName)
    (γt : GName) (C : Data) (n : Nat) (F : IProp GF) (hA : armStep γ P W Pk γ.db.ns F C n) :
    cmtInvKc γ P W Pk i0 KB IC gic γt ∗ bbolt.boltState γ.db (1 : Qp).half C ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ F ∗ cntLb γ n ⊢
      |NC={⊤}=> bbolt.boltState γ.db (1 : Qp).half C ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
        F ∗ cntLb γ (n + 1) := by
  iintro ⟨#Hinv, Hs, Hopn, Hi, #Hlb⟩ Hnc
  iunfold cmtInvKc at Hinv
  icases Hinv with ⟨-, -, -, -, #Hinv⟩
  iinv Hinv with Hb Hclose
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyK at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, #Hfk0, Hregs, >Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  -- the record's committed data is the batch lock's `C` (its half, lent and put back)
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V γ.db (1 : Qp).half C).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree γ.db _ _ C Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hsub : cmtMask γ.db.ns ⊆ ⊤ \ ↑cmtN := by
    intro x hx
    rw [Iris.Std.LawfulSet.mem_diff] at hx ⊢
    exact ⟨CoPset.mem_full, hx.2⟩
  imod ((hA C).trans (fupd_mask_mono hsub)) $$ [$Hi $Hregs $Hlb] with ⟨Hi, Hregs, #Hlb'⟩
  imod Hclose $$ [Hh Hhole HK Hregs Hct] with -
  · inext
    ileft
    iunfold cmtBodyK
    ileft
    iexists C, Dl
    iframe HK Hregs Hct
    iframe #
    iapply dbCrashKeep_putSame γ.db i0 Dl C ν'
    iframe Hhole
    isimp only [backend.dbHalfV, onFs_some hfs]
    iexact Hh
  imodintro
  iframe Hnc Hopn Hi Hlb'
  iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half C).2
  iexists ν'
  iexact Hs

open Classical in
/-- **A stopping commit point in crash mode** (G1): as `cmtK_commitAU`, paid with the rest of the open flag
(`stopPay`): the backend stops there (`opn_stop_cmt`) and the record, stepped to `S`, stays in the invariant beside
`bStopped` (for `Close`, which reaches it there: bbolt's W5), where the plain stop takes the invariant's half out.
The batch lock's half at `S` is given back, with half the record's token (`recTok`, for `Close`; T1: the other half
stays beside the record). -/
theorem cmtK_stopAU [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → IProp GF) (gic : GName) (γt : GName) (D S : Data)
    (F : IProp GF) (hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns) :
    cmtInvKc γ P W Pk i0 KB IC gic γt ∗ bbolt.boltState γ.db (1 : Qp).half D ∗
        dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ stopPay γ ∗ F ∗ certK γ P W Pk F S IC ⊢
      notCrashed -∗ AU <{ ∃∃ (D' : Data) (ν : Nat), bbolt.boltStateV γ.db 1 D' ν }> @ ⊤ \ ↑γ.db.ns, ∅
        <{ ⌜D' = D⌝ ∗ bbolt.boltSynced γ.db ν ∗ bbolt.boltStateV γ.db 1 S (ν + 1),
           COMM notCrashed ∗ bbolt.boltState γ.db (1 : Qp).half S ∗ bStopped γ ∗ recTok γ ∗ F }> := by
  iintro ⟨#Hinv, Hs, Hopn, Hsp, HF, Hcert⟩ Hnc
  iauintro
  unfold atomic_acc
  iunfold cmtInvKc at Hinv
  icases Hinv with ⟨#Hstep, #Hlaw, -, -, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyK at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, #Hfk0, Hregs, >Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · unfold bStopped
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  icases HK with >HK
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  icases (bbolt.boltState_eq_V γ.db (1 : Qp).half D).1 $$ Hs with ⟨%ν', Hs⟩
  ihave %HD := bbolt.boltStateV_agree γ.db _ _ D Dc ν' ν $$ [Hs Hh]
  · iframe Hs Hh
  obtain ⟨rfl, rfl⟩ := HD
  have hfr : ∀ (X : Data) (μ : Nat), bbolt.boltStateV (GF := GF) γ.db 1 X μ ⊣⊢
      bbolt.boltStateV γ.db (1 : Qp).half X μ ∗ bbolt.boltStateV γ.db (1 : Qp).half X μ := by
    intro X μ
    conv => lhs; rw [← Qp.half_add_half 1]
    exact (bbolt.boltStateV_fractional γ.db X μ).fractional _ _
  ihave Hw := (hfr D ν').2 $$ [Hs Hh]
  · iframe Hs Hh
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists D, ν'
  iframe Hw
  isplit
  · -- abort: as `cmtK_commitAU`'s
    iintro Hw
    imod Hcl with -
    icases (hfr D ν').1 $$ Hw with ⟨Hs, Hh⟩
    imod Hclose $$ [Hh Hhole HK Hregs Hct] with -
    · inext
      ileft
      iunfold cmtBodyK
      ileft
      iexists D, Dl
      iframe HK Hregs Hct
      iframe #
      iapply dbCrashKeep_putSame γ.db i0 Dl D ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hopn Hsp Hnc HF Hcert
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half D).2
    iexists ν'
    iexact Hs
  · -- the stop: the backend stopped, the record stepped to `S` kept beside it
    iintro ⟨-, -, Hw⟩
    imod Hcl with -
    imod opn_stop_cmt γ $$ [$Hopn $Hsp] with #Hbs
    imod certK_get γ P W Pk F S IC $$ [$Hlaw $Hcert $HF] with ⟨HF, #Hic⟩
    icases (hfr S (ν' + 1)).1 $$ Hw with ⟨Hs, Hh⟩
    iunfold kbStepI at Hstep
    icases Hstep with #Hstep
    imod Hstep $$ %Dl %D %S HK Hic with HK
    icases recTokF_halves γ $$ Hct with ⟨Hct, Hct2⟩
    imod Hclose $$ [Hh Hhole HK Hct2] with -
    · inext
      ileft
      iunfold cmtBodyK
      iright
      iframe Hbs
      ileft
      iexists (if S = D then Dl else D), S
      iframe HK Hct2
      iapply dbCrashKeep_putStep γ.db i0 Dl D S ν'
      iframe Hhole
      isimp only [backend.dbHalfV, onFs_some hfs]
      iexact Hh
    imodintro
    iframe Hnc Hbs Hct HF
    iapply (bbolt.boltState_eq_V γ.db (1 : Qp).half S).2
    iexists (ν' + 1)
    iexact Hs

end proof

end backend
end EtcdGrove
end Perennial
