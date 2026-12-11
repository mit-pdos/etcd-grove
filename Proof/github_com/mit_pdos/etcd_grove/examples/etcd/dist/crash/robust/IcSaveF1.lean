/- Lean-first (no Rocq counterpart).

**SCRATCH (not for landing; the hSC lead's request 2026-12-11, 4d option F1): the certificate law at save points, the
hook handing the lock's resource out in a "held" form `Pkh` with a give-back `Sv`.**

Why (options 1, 2, 3 of `IcSaveDraft.lean` fail): the law must hold only between a commit's pre-commit save and its
commit point, inside one lock session (Go: `batchTxBuffered.unsafeCommit`, batch_tx.go:381-400, at the fork
d3feef9). A persistent witness outlives the session, and a token can be kept or dropped. F1 makes the session itself
the witness: the hook's post gives the lock's resource as `Pkh` (the server's: the clean flag's quarter at `true`)
and `Sv` (the other quarter), the law is stated at `Pkh`, and the backend gives `Sv` back (`Sv -∗ Pkh -∗ Pk`) after
the commit point on every path, before the lock is released (`batchFree` takes `Pk`). No holder of `Pkh` exists
outside a session, so the law never meets a stale state.

## Part 1 (backend): `hooksSpecH`, the give-back, `isBackendXH`
* `hooksSpecH γ P Pk Pkh Sv b t h`: `hooksSpec` whose post is `Pkh ∗ Sv`; the nil arm converts `Pk` itself.
* `isBackendXH`: `isBackendX` with `∃ Pkh Sv` beside the hooks: the hooks' contract at them, the give-back, and the
  commit invariant at `Pkh` (`C Pkh`). One existential, so the hooks and the law agree with no ghost name (no gic
  pair, no allocation).
* (h) `isBackend_H`: today's `isBackend` gives the new one at `Pkh := Pk`, `Sv := True`.
* (c)/(g) `obsInX_giveBack`: the commit point's frame back at `Pk`.

## Part 2 (server): the clean flag
`cleanI`, the consInv side; `cleanPk`/`cleanPkh`/`cleanSv` the lock's; `clean_save`, `clean_giveBack`, `clean_retire`,
`clean_read`: (b).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.IcSaveDraft

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.server.v3.storage.backend

section backendF1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **F1's `hooksSpec`**: the hook's post gives the lock's resource held (`Pkh`) and the give-back resource `Sv`;
a nil hook converts `Pk` itself (only a trivial split is possible there: `Pkh := Pk`, `Sv := True`). -/
def hooksSpecH (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc) (h : GoInterface) : IProp GF :=
  iprop((⌜h = GoInterface.nil⌝ ∗ □ (Pk -∗ Pkh ∗ Sv)) ∨ ∃ ho : GoInterfaceOk, ⌜h = GoInterface.ok ho⌝ ∗
    □ ∀ (st : BSess) (stop : Bool) (m u : Nat),
      {{ batchLocked γ P b st ∗ Pk ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
        (App (Val #(methods ho.ty go!"OnPreCommitUnsafe" ho.v))
          (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pkh ∗ Sv ∗ payIn γ st stop m u ∗
          ⌜hookStep P st st'⌝ }})

instance hooksSpecH_persistent (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc) (h : GoInterface) :
    Persistent (hooksSpecH γ P Pk Pkh Sv b t h) := by
  unfold hooksSpecH; infer_instance

/-- (h) **Today's hooks contract is F1's at the trivial split.** -/
theorem hooksSpecH_of_hooksSpec (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc) (h : GoInterface) :
    hooksSpec (GF := GF) γ P Pk b t h ⊢ hooksSpecH γ P Pk Pk iprop(True) b t h := by
  iintro #Hs
  unfold hooksSpec hooksSpecH
  icases Hs with (%Hn | ⟨%ho, %Hho, #Hh⟩)
  · ileft
    isplitr
    · ipureintro; exact Hn
    · iintro !> HPk
      iframe HPk
  · iright
    iexists ho
    isplitr
    · ipureintro; exact Hho
    iintro !> %st %stop %m %u %Φ !> Hpre HΦ
    iapply Hh $$ %st %stop %m %u Hpre
    iintro !> ⟨%st', Hl, HPk, Hpay, %Hst⟩
    iapply HΦ
    iexists st'
    iframe Hl HPk Hpay
    ipureintro; exact Hst

/-- **F1's commit invariant in crash mode**: today's, with the client law at the held resource `Pkh`. -/
def cmtInvKcH (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) : IProp GF :=
  iprop(kbStepI KB IC ∗ kbSyncI KB Out ∗ kbIcLaw γ P W Pkh KB IC ∗
    bModeGic γ gic ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
    bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out ∗
    inv cmtN iprop(cmtBodyK γ P W Pk i0 KB γt ∨ (crashed ∗ token γt)))

/-- At `Pkh := Pk` it is today's (no allocation: the same names, the same saved predicates). -/
theorem cmtInvKcH_Pk (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) :
    cmtInvKcH (GF := GF) γ P W Pk Pk i0 KB IC Out gic gout γt = cmtInvKc γ P W Pk i0 KB IC Out gic gout γt := rfl

/-- **F1's commit invariant in the mode `md`**. -/
def cmtInvMH (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) : BMode hlc GF → IProp GF
  | .plain => cmtInv γ P W Pk
  | .crash i0 KB IC Out gic gout γt _ _ => cmtInvKcH γ P W Pk Pkh i0 KB IC Out gic gout γt

theorem cmtInvMH_Pk (γ : BNames) (P : BParams) (W Pk : IProp GF) (md : BMode hlc GF) :
    cmtInvMH (GF := GF) γ P W Pk Pk md = cmtInvM γ P W Pk md := by
  cases md <;> rfl

/-- **F1's `isBackendX`**: the held resource `Pkh`, the give-back resource `Sv`, the hooks' contract at them, the
give-back `Sv -∗ Pkh -∗ Pk`, and the commit invariant at `Pkh` (`C Pkh`), under one existential. -/
def isBackendXH (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (C : IProp GF → IProp GF) : IProp GF :=
  iprop(□ ∃ (t rt tm db lg : Loc) (h : GoInterface) (Pkh Sv : IProp GF),
    bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗ bF go!"batchLimit" b ↦□ P.limit ∗
    bF go!"lg" b ↦□ lg ∗ zapLoggerOk lg ∗ bF go!"hooks" b ↦□ h ∗ beOf t ↦□ b ∗
    rtmuOf (backend.baseOf rt) ↦□ tm ∗ hooksSpecH γ P Pk Pkh Sv b t h ∗ □ (Sv -∗ Pkh -∗ Pk) ∗
    sync.isMutex (muOf t) (batchFree γ P W Pk b t) ∗
    sync.isRWMutexGuard (rmuOf (backend.baseOf rt)) (rtRes γ P rt) ∗
    sync.isRWMutexGuard tm (fun q => tmTok γ q) ∗
    sync.isMutex (cmuOf b) (cacheRes γ P b) ∗ cacheInv γ ∗ metricsInv b ∗
    sync.isRWMutexGuard (bF go!"mu" b) (fun q => bF go!"db" b ↦{DFrac.own q} db) ∗
    isDB db γ.db ∗ ⌜P.Wf⌝ ∗
    (∃ path : GoString, bDBAt γ db path ∗ dbFile db γ.db path) ∗
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗
    C Pkh)

/-- **F1's `isBackend`**: the mode's commit invariant at the held resource. -/
def isBackendH (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) : IProp GF :=
  isBackendXH γ P W Pk b (fun Pkh => iprop(∃ md : BMode hlc GF, cmtInvMH γ P W Pk Pkh md ∗ bModeTag γ md.tagOf))

/-- (h) **Today's `isBackend` gives F1's**, at `Pkh := Pk`, `Sv := True`, the give-back `fun _ => id`: what the
four bootstrap posts (through `bootOk`'s `newPostKM`) and every other producer of `isBackend` give is F1's, with no
ghost allocated. -/
theorem isBackend_H (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) :
    isBackend (hlc := hlc) (GF := GF) γ P W Pk b ⊢ isBackendH γ P W Pk b := by
  iintro #Hb
  unfold isBackend isBackendX at *
  unfold isBackendH isBackendXH
  icases Hb with ⟨%t, %rt, %tm, %db, %lg, %h, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #Hh, #H9, #H10, #H11,
    #H12, #H13, #H14, #H15, #H16, %H17, #H18, %H19, ⟨%md, #Hc, #Ht⟩⟩
  ihave #HhH := hooksSpecH_of_hooksSpec γ P Pk b t h $$ Hh
  iintro !>
  iexists t, rt, tm, db, lg, h, Pk, iprop(True)
  iframe H1 H2 H3 H4 H5 H6 H7 H8 HhH H9 H10 H11 H12 H13 H14 H15 H16 H18
  isplitr
  · iintro !> - HPk; iexact HPk
  isplitr
  · ipureintro; exact H17
  isplitr
  · ipureintro; exact H19
  iexists md
  rw [cmtInvMH_Pk]
  iframe Hc Ht

/-- (c)/(g) **The commit point's frame given back**: after the commit point (or at no commit, batch_tx.go:284-286,
or at a stop), the inputs at the held resource and the give-back resource are the inputs at `Pk`, which the lock's
release (`batchFree`) takes. -/
theorem obsInX_giveBack (γ : BNames) (P : BParams) (W Pk Pkh Sv : IProp GF) (S : Data) (X : VData) :
    □ (Sv -∗ Pkh -∗ Pk) ∗ obsInX (GF := GF) γ P W Pkh S X ∗ Sv ⊢ obsInX γ P W Pk S X := by
  iintro ⟨#Hg, Ho, HSv⟩
  unfold obsInX
  icases Ho with ⟨HW, HPkh, Hv, Hd, Hh, Hr, Hf⟩
  ihave HPk := Hg $$ HSv HPkh
  iframe

/-- (a) under F1 **the commit point still gets the certificate**, the frame `obsInX … Pkh … ∗ Sv ∗ R` kept whole:
`certK_get` at `Pkh` (the rest `R` holds `Sv`). -/
theorem certK_get_H (γ : BNames) (P : BParams) (W Pkh Sv : IProp GF) (KB : Data → Data → IProp GF)
    (Dl Dn S : Data) (X : VData) (R : IProp GF) (IC : Data → Data → IProp GF) :
    kbIcLaw (GF := GF) γ P W Pkh KB IC ∗ KB Dl Dn ∗ (obsInX γ P W Pkh S X ∗ Sv ∗ R)
      ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ KB Dl Dn ∗ (obsInX γ P W Pkh S X ∗ Sv ∗ R) ∗ □ IC Dn S := by
  iintro ⟨#Hl, HK, HF⟩
  ihave Hc : certK γ P W Pkh iprop(obsInX γ P W Pkh S X ∗ Sv ∗ R) Dn S IC $$ []
  · unfold certK
    ileft
    iexists X, iprop(Sv ∗ R)
    ipureintro; exact ⟨.rfl, .rfl⟩
  imod (certK_get γ P W Pkh iprop(obsInX γ P W Pkh S X ∗ Sv ∗ R) KB Dl Dn S IC) $$ [Hc HK HF]
    with ⟨HK, HF, #Hic⟩
  · iframe Hl Hc HK HF
  imodintro
  iframe HK HF Hic

end backendF1

/-! ## Part 2 (server): the clean flag (b) -/

section cleanF1
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The protocol's side of the clean flag** (to sit in `consInv`, at the current backend's stored index `mi`):
half of `γcl`; when `true`, no entry's writes are done above the stored index (`eff ≤ mi`). -/
def cleanI (γcl : GName) (s : ApplyState) (mi : w64) : IProp GF :=
  iprop(∃ c : Bool, ghostVar γcl (1 : Qp).half c ∗ ⌜c = true → uint.Z s.eff ≤ uint.Z mi⌝)

/-- **The lock's side** (in `Pk`, `metaTMR`'s row): the other half, at any value. -/
def cleanPk (γcl : GName) : IProp GF := iprop(∃ c : Bool, ghostVar γcl (1 : Qp).half c)

/-- **Held** (in `Pkh`, between the hook's save and the give-back): a quarter at `true`. -/
def cleanPkh (γcl : GName) : IProp GF := ghostVar γcl (1 : Qp).half.half true

/-- **The give-back resource** `Sv`: the other quarter at `true`. -/
def cleanSv (γcl : GName) : IProp GF := ghostVar γcl (1 : Qp).half.half true

/-- (b) **The save** (`commit_save_auR`'s step, with its `commitOk s k`: `eff ≤ k`, `k` the new stored index): the
flag to `true`, the lock's half split into the held quarter and the give-back quarter. -/
theorem clean_save (γcl : GName) (s : ApplyState) (mi k : w64) (hk : uint.Z s.eff ≤ uint.Z k) :
    cleanI (GF := GF) γcl s mi ∗ cleanPk γcl ==∗ cleanI γcl s k ∗ cleanPkh γcl ∗ cleanSv γcl := by
  try unfold cleanI
  try unfold cleanPk
  try unfold cleanPkh
  try unfold cleanSv
  iintro ⟨⟨%c, Hi, -⟩, ⟨%c', Hp⟩⟩
  imod ghostVar_update_halves true γcl c c' $$ Hi Hp with ⟨Hi, Hp⟩
  icases (ghostVar_split_half γcl (1 : Qp).half true).1 $$ Hp with ⟨Hh, Hs⟩
  imodintro
  isplitl [Hi]
  · iexists true
    iframe Hi
    ipureintro; intro _; exact hk
  iframe Hh Hs

/-- (c)/(g) **The give-back**: the two quarters are the lock's half again. -/
theorem clean_giveBack (γcl : GName) : cleanSv (GF := GF) γcl -∗ cleanPkh γcl -∗ cleanPk γcl := by
  unfold cleanPk cleanPkh cleanSv
  iintro Hs Hh
  iexists true
  iapply (ghostVar_split_half γcl (1 : Qp).half true).2
  iframe Hs Hh

/-- (b) **The retirement** at the post-lock hook (the apply thread, holding the lock's `Pk`; `pending` set): the flag
to `false`, which every later protocol step keeps. -/
theorem clean_retire (γcl : GName) (s s' : ApplyState) (mi mi' : w64) :
    cleanI (GF := GF) γcl s mi ∗ cleanPk γcl ==∗ cleanI γcl s' mi' ∗ cleanPk γcl := by
  try unfold cleanI
  try unfold cleanPk
  try unfold cleanPkh
  try unfold cleanSv
  iintro ⟨⟨%c, Hi, -⟩, ⟨%c', Hp⟩⟩
  imod ghostVar_update_halves false γcl c c' $$ Hi Hp with ⟨Hi, Hp⟩
  imodintro
  isplitl [Hi]
  · iexists false; iframe Hi; ipureintro; intro h; cases h
  · iexists false; iexact Hp

/-- (b) **A step that keeps `eff` and the stored index** (`skip_doneR`: `p` only; `ci_advance`) keeps the side. -/
theorem cleanI_mono (γcl : GName) (s s' : ApplyState) (mi : w64) (he : s'.eff = s.eff) :
    cleanI (GF := GF) γcl s mi ⊢ cleanI γcl s' mi := by
  try unfold cleanI
  try unfold cleanPk
  try unfold cleanPkh
  try unfold cleanSv
  iintro ⟨%c, Hi, %h⟩
  iexists c
  iframe Hi
  ipureintro; rw [he]; exact h

/-- (b) **The law's read** (at the commit point, `obsInX` at `Pkh`): the held quarter pins the flag `true`, so the
protocol's state has no writes done above the stored index. -/
theorem clean_read (γcl : GName) (s : ApplyState) (mi : w64) :
    cleanI (GF := GF) γcl s mi ∗ cleanPkh γcl ⊢ ⌜uint.Z s.eff ≤ uint.Z mi⌝ ∗ cleanI γcl s mi ∗ cleanPkh γcl := by
  try unfold cleanI
  try unfold cleanPk
  try unfold cleanPkh
  try unfold cleanSv
  iintro ⟨⟨%c, Hi, %h⟩, Hh⟩
  icombine Hi Hh gives %Hc
  obtain ⟨-, rfl⟩ := Hc
  isplitr
  · ipureintro; exact h rfl
  isplitl [Hi]
  · iexists true
    iframe Hi
    ipureintro; exact h
  iexact Hh

end cleanF1

end bkImage
end EtcdGrove
end Perennial
