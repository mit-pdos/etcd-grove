/- Lean-first (no Rocq counterpart).

**SCRATCH (not for landing; the hSC lead's request 2026-12-11, #92 7617893668 option (A)): the commit certificate law
at save points only.**

`kbIcLaw` (InvBackend.lean) quantifies over every `obsInX` at the batch lock, so it must certify data no commit ever
commits: at the member's lock, after entry `i`'s writes_done and before the next pre-commit hook, `S` has entry `i`'s
writes beside the stored index `i-1`, and no arm of `kbIC` holds (the report's countermodel). Go never commits that
`S`: `batchTxBuffered.unsafeCommit` (storage/backend/batch_tx.go:381-384, fork ffcd2bf6) runs
`hooks.OnPreCommitUnsafe(t)` before `t.batchTx.commit(stop)` (:399), and the server's hook runs
`indexer.UnsafeSave(tx)` first (storage/hooks.go:45-46), which stores `consistentIndex` (cindex.go `UnsafeSave`), the
index the post-lock-inside-apply hook (server.go:2491-2497) set when the entry's own transaction took the batch lock.

## Part 1: the backend side (the text change, drafted here as `…S` definitions)

The save point is something only the commit point holds: the hook's post. So the backend's hook contract gives a
persistent save witness `□ Sv st'.S` of the data it leaves (`hookFnSpecS`), and the certificate law takes it as a
premise (`kbIcLawS`); the commit point's certificate input carries it beside the frame's split (`certKS`). `Sv` is
the crash mode's (like `Out`/`gout`); plain mode and hook-less clients choose `fun _ => True`, where the restricted
law is the old one (`kbIcLawS_true`). Proved here: the restricted law is weaker (`kbIcLawS_of_kbIcLaw`), the commit
point still gets the certificate (`certKS_get`, `certK_get`'s proof), the commit point builds its input from the
hook's witness (`certKS_of_hook`), and the strengthened hook contract implies today's (`hookFnSpec_of_S`).

## Part 2: the server side

`srvRowImg`: the minimal row content beyond the KV half; `rowNames.law`, `rowImgAtSave.law`: the row's obligations
(hypotheses, no `sorry`); `srvImg_at_save`: kbIC's image arm at a save point from the KV half (d6 a3's
`srvIcKV_law`, its statement copied as the hypothesis `hKV`, 8a5ca25156) and the two obligations;
`srvLentICkS_of`: the restricted `srvLentICk` law at `kbIcLawS`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SrvLentICDraft
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvIcKVRow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.server.v3.storage.backend

/-! ## Part 1: the backend's law at save points -/

section backendDraft
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **Draft `kbIcLaw`** (InvBackend.lean:2217): the certificate of `S` required only at a save point, `□ Sv S`
(the pre-commit hook's witness of the data it left, `hookFnSpecS`). -/
def kbIcLawS (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ obsInX γ P W Pk S X -∗ □ Sv S -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> KB Dl Dn ∗ obsInX γ P W Pk S X ∗ □ IC Dn S)

instance kbIcLawS_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) :
    Persistent (kbIcLawS γ P W Pk KB IC Sv) := by
  unfold kbIcLawS; infer_instance

/-- **Polarity**: the restricted law is weaker than today's, at every `Sv` (every proof of `kbIcLaw` proves it). -/
theorem kbIcLawS_of_kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) :
    kbIcLaw (GF := GF) γ P W Pk KB IC ⊢ kbIcLawS γ P W Pk KB IC Sv := by
  iintro #Hl
  iunfold kbIcLaw at Hl
  iunfold kbIcLawS
  iintro !> %Dl %Dn %S %X HK Ho #-
  imod Hl $$ %Dl %Dn %S %X HK Ho with ⟨HK, Ho, #Hic⟩
  imodintro
  iframe HK Ho Hic

/-- At the trivial witness the restricted law is today's (plain mode, a backend without hooks). -/
theorem kbIcLawS_true (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) :
    kbIcLawS (GF := GF) γ P W Pk KB IC (fun _ => iprop(True)) ⊢ kbIcLaw γ P W Pk KB IC := by
  iintro #Hl
  iunfold kbIcLawS at Hl
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho
  imod Hl $$ %Dl %Dn %S %X HK Ho [] with ⟨HK, Ho, #Hic⟩
  · iintro !>; itrivial
  imodintro
  iframe HK Ho Hic

/-- **Draft `certK`** (InvBackend.lean:2382): the frame's split, with the hook's save witness of `S`. -/
def certKS (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (Dn S : Data)
    (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) : IProp GF :=
  iprop((∃ (X : VData) (R : IProp GF),
      ⌜(F ⊢ obsInX γ P W Pk S X ∗ R) ∧ (obsInX γ P W Pk S X ∗ R ⊢ F)⌝ ∗ □ Sv S) ∨ □ IC Dn S)

/-- **Draft `certK_get`**: the commit point (CommitK.lean:113) still gets the certificate, `certK_get`'s proof with
the witness passed to the law. -/
theorem certKS_get (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (KB : Data → Data → IProp GF)
    (Dl Dn S : Data) (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) :
    kbIcLawS (GF := GF) γ P W Pk KB IC Sv ∗ certKS γ P W Pk F Dn S IC Sv ∗ KB Dl Dn ∗ F
      ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ KB Dl Dn ∗ F ∗ □ IC Dn S := by
  iintro ⟨#Hl, Hc, HK, HF⟩
  unfold certKS
  icases Hc with (⟨%X, %R, %Hs, #Hsv⟩ | #Hic)
  · ihave HF := Hs.1 $$ HF
    icases HF with ⟨Ho, HR⟩
    iunfold kbIcLawS at Hl
    imod Hl $$ %Dl %Dn %S %X HK Ho Hsv with ⟨HK, Ho, #Hic⟩
    imodintro
    iframe Hic HK
    iapply Hs.2
    iframe
  · imodintro
    iframe HK HF Hic

/-- **The commit point's input** (batchTxBuffered__unsafeCommit.lean:272's `Hcert`, crash case): the frame
`obsInX … S X ∗ R` split exactly, and the hook's witness `□ Sv S`, at the data `S = st'.S` the hook left. -/
theorem certKS_of_hook (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) (X : VData) (R : IProp GF)
    (Dn : Data) (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) :
    □ Sv S ⊢ certKS (GF := GF) γ P W Pk iprop(obsInX γ P W Pk S X ∗ R) Dn S IC Sv := by
  iintro #Hsv
  unfold certKS
  ileft
  iexists X, R
  isplit
  · ipureintro; exact ⟨.rfl, .rfl⟩
  · iexact Hsv

/-- **Draft `hookFnSpec`** (InvBackend.lean:1622; likewise `hooksSpec`, `hooksReq`, `hooksReqD`): the hook's post
adds the save witness of the data it leaves. -/
def hookFnSpecS (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc) (f : GoFunc) (Sv : Data → IProp GF) :
    IProp GF :=
  iprop(□ ∀ (st : BSess) (stop : Bool) (m u : Nat),
    {{ batchLocked γ P b st ∗ Pk ∗ ⌜hookPre P st⌝ ∗ payIn γ st stop m u }}
      (App (Val #f) (Val #(interface.mkOk (go.GoType.PointerType batchTxBuffered.ty) #t)))
    {{ RET #(); ∃ st' : BSess, batchLocked γ P b st' ∗ Pk ∗ payIn γ st stop m u ∗
        ⌜hookStep P st st'⌝ ∗ □ Sv st'.S }})

instance hookFnSpecS_persistent (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc) (f : GoFunc)
    (Sv : Data → IProp GF) : Persistent (hookFnSpecS (GF := GF) γ P Pk b t f Sv) := by
  unfold hookFnSpecS; infer_instance

/-- The strengthened hook contract gives today's (every consumer of `hookFnSpec` is unaffected). -/
theorem hookFnSpec_of_S (γ : BNames) (P : BParams) (Pk : IProp GF) (b t : Loc) (f : GoFunc)
    (Sv : Data → IProp GF) :
    hookFnSpecS (GF := GF) γ P Pk b t f Sv ⊢ hookFnSpec γ P Pk b t f := by
  iintro #Hs
  unfold hookFnSpecS hookFnSpec
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, HPk, %Hpre, Hpay⟩ HΦ
  iapply Hs $$ %st %stop %m %u [Hl HPk Hpay]
  · iframe Hl HPk Hpay
    ipureintro; exact Hpre
  iintro !> ⟨%st', Hl, HPk, Hpay, %Hst, -⟩
  iapply HΦ
  iexists st'
  iframe Hl HPk Hpay
  ipureintro; exact Hst

/-! ### Option 3 (scratch): the save token consumed by the law -/

/-- **Option 3's law**: the save token `Sv S` (not persistent) is consumed. -/
def kbIcLawT (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ obsInX γ P W Pk S X -∗ Sv S -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> KB Dl Dn ∗ obsInX γ P W Pk S X ∗ □ IC Dn S)

instance kbIcLawT_persistent (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) :
    Persistent (kbIcLawT γ P W Pk KB IC Sv) := by
  unfold kbIcLawT; infer_instance

theorem kbIcLawT_of_kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) :
    kbIcLaw (GF := GF) γ P W Pk KB IC ⊢ kbIcLawT γ P W Pk KB IC Sv := by
  iintro #Hl
  iunfold kbIcLaw at Hl
  iunfold kbIcLawT
  iintro !> %Dl %Dn %S %X HK Ho -
  imod Hl $$ %Dl %Dn %S %X HK Ho with ⟨HK, Ho, #Hic⟩
  imodintro
  iframe HK Ho Hic

theorem kbIcLawT_true (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) :
    kbIcLawT (GF := GF) γ P W Pk KB IC (fun _ => iprop(True)) ⊢ kbIcLaw γ P W Pk KB IC := by
  iintro #Hl
  iunfold kbIcLawT at Hl
  iunfold kbIcLaw
  iintro !> %Dl %Dn %S %X HK Ho
  imod Hl $$ %Dl %Dn %S %X HK Ho [] with ⟨HK, Ho, #Hic⟩
  · itrivial
  imodintro
  iframe HK Ho Hic

/-- **Option 3's commit-point input**: the frame's split with the hook's save token. -/
def certKT (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (Dn S : Data)
    (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) : IProp GF :=
  iprop((∃ (X : VData) (R : IProp GF),
      ⌜(F ⊢ obsInX γ P W Pk S X ∗ R) ∧ (obsInX γ P W Pk S X ∗ R ⊢ F)⌝ ∗ Sv S) ∨ □ IC Dn S)

/-- (a) The commit point still gets the certificate, the token consumed. -/
theorem certKT_get (γ : BNames) (P : BParams) (W Pk : IProp GF) (F : IProp GF) (KB : Data → Data → IProp GF)
    (Dl Dn S : Data) (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) :
    kbIcLawT (GF := GF) γ P W Pk KB IC Sv ∗ certKT γ P W Pk F Dn S IC Sv ∗ KB Dl Dn ∗ F
      ={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=∗ KB Dl Dn ∗ F ∗ □ IC Dn S := by
  iintro ⟨#Hl, Hc, HK, HF⟩
  unfold certKT
  icases Hc with (⟨%X, %R, %Hs, Hsv⟩ | #Hic)
  · ihave HF := Hs.1 $$ HF
    icases HF with ⟨Ho, HR⟩
    iunfold kbIcLawT at Hl
    imod Hl $$ %Dl %Dn %S %X HK Ho Hsv with ⟨HK, Ho, #Hic⟩
    imodintro
    iframe Hic HK
    iapply Hs.2
    iframe
  · imodintro
    iframe HK HF Hic

/-- The commit point builds its input from the hook's token. -/
theorem certKT_of_hook (γ : BNames) (P : BParams) (W Pk : IProp GF) (S : Data) (X : VData) (R : IProp GF)
    (Dn : Data) (IC : Data → Data → IProp GF) (Sv : Data → IProp GF) :
    Sv S ⊢ certKT (GF := GF) γ P W Pk iprop(obsInX γ P W Pk S X ∗ R) Dn S IC Sv := by
  iintro Hsv
  unfold certKT
  ileft
  iexists X, R
  iframe Hsv
  ipureintro; exact ⟨.rfl, .rfl⟩

end backendDraft

/-! ## Part 2: the server's image arm at a save point -/

section serverDraft
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The member's lock with the server's row `srvRow` keyed by the key's request names `κ.2.1` (R1: the row's read
names agree with them, `rowNamesOk`). -/
abbrev srvLk (cl : Cluster) (γA' : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (γw γl : GName)
    (γp : mvcc.KBReal → GName) (κ : SrvCKey) : IProp GF :=
  p15Lock cl γA' π bk.γB bk.P (srvRow κ.2.1 γw γl γp bk) κ

/-- **R1's discharge at a first start**: the server publishes its own read names `ρ.rd`, and the key's request names
are the run's own (`compK`'s `n.ρo` at `.fresh`). -/
theorem rowNamesOk_self (ρ : ReqNames) : rowNamesOk ρ ρ.rd :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩

/-- **R1's discharge at a restart**: the key's request names are the image's writer `ρo` (`compK`'s `n.ρo`), and
`compK`'s `.crashed` arm gives `restartNames ρo ρ` for the server's `ρ`: raft's names equal, the KV names congruent. -/
theorem rowNamesOk_restart {ρo ρ : ReqNames} (h : restartNames ρo ρ) : rowNamesOk ρo ρ.rd :=
  ⟨h.1, h.2.1⟩

/-- The commit point's mask. -/
abbrev cmtMask (bk : mvcc.KBReal) : CoPset := (⊤ \ ↑bk.γB.db.ns) \ ↑cmtN

/-- **The row's image content at a save point** (the minimal extra beyond the KV half; what `bkImg` reads that
`srvIcKV` does not): a committed prefix `A` reaching the stored index, whose KV model and compaction revision are the
store's `L` and `c` (the KV half's), the rest buckets at it (`imageRestAt`, or the index-0 alarm case), its state
reachable (`imageStOk`), the stored term its last entry's (`bkTermRow`), the raft-term key certified (`rkCert`), the
configuration at the index and the stored `confState` (`confAt`, `confRowW`), and the index non-zero (a published row
saves only after its first writes_done). -/
def srvRowImg (κ : SrvCKey) (S : Data) (L : mvcc.Log) (c : Int) : IProp GF :=
  iprop(∃ (A : List EntryModel) (m : Membership),
    srvRLogLb κ.2.1.rd.raft A ∗
    ⌜uint.Z (metaIdxOf S) = uint.Z κ.2.1.rd.raft.ai0 + A.length ∧
      (imageRestAt κ.2.1.rd.kv (srvCKeyγ κ).boot (metaIdxOf S) (κ.2.1.rd.raft.pre ++ A) S ∨
        (metaIdxOf S = W64 0 ∧ S.lookup go!"alarm" = none ∧
          imageRestAt κ.2.1.rd.kv (srvCKeyγ κ).boot (metaIdxOf S) (κ.2.1.rd.raft.pre ++ A)
            (S.insert go!"alarm" ∅))) ∧
      imageStOk (kvModel κ.2.1.rd.kv A) (crevOf κ.2.1.rd.kv A) ∧ bkTermRow A S ∧
      kvModel κ.2.1.rd.kv A = L ∧ crevOf κ.2.1.rd.kv A = c ∧ metaIdxOf S ≠ W64 0⌝ ∗
    rkCert (srvCKeyγ κ).cl (metaRaftTermOf S) ∗
    confAt (srvCKeyγ κ).cl (uint.nat (metaIdxOf S)) m ∗ confRowW (srvCKeyγ κ).cl (metaIdxOf S) S m)

/-- **Row obligation 2 (d6 a5's row, at a save point)**: at the member's lock, at data `S` the pre-commit hook left
(`□ Sv S`), for the store's log `L` with a committed prefix `A` modelling it (the KV half's `kvNx` witness) and
`S`'s `Key` bucket its image, the row gives `srvRowImg κ S L c`. Why the row can: at a save the stored index is the
protocol's consistent index `k` with entry `k`'s writes done (the post-lock hook set `k` when the entry's
transaction took the lock, server.go:2491; `UnsafeSave` stored it, cindex.go), so the store's log is the KV model
of the committed prefix ending at `k` (its rest buckets, conf and term rows likewise); between writes_done and the
save the stored index lags, which is why the obligation is only at `□ Sv S`. -/
def rowImgAtSave.law (cl : Cluster) (γA' : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (γw γl : GName)
    (γp : mvcc.KBReal → GName) (κ : SrvCKey) (Sv : Data → IProp GF) : Prop :=
  ⊢ □ ∀ (S : Data) (X : VData) (L : mvcc.Log) (c : Int) (u : Bool) (A : List EntryModel),
    obsInX (GF := GF) bk.γB bk.P (mvcc.api.mvccW bk.gx) (srvLk cl γA' π bk γw γl γp κ) S X -∗ □ Sv S -∗
      srvRLogLb κ.2.1.rd.raft A -∗ ⌜kvModel κ.2.1.rd.kv A = L⌝ -∗ □ mvcc.api.mvccImage S L c u -∗
      |={cmtMask bk}=> obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) (srvLk cl γA' π bk γw γl γp κ) S X ∗
        □ srvRowImg κ S L c

/-- **kbIC's image arm at a save point**: at a published row (the flag `γp bk` at `true`), from the store half
(`srvIcKVk_law`, d6 a3's at the row keyed by `κ.2.1`: its read names are the key's raft names and congruent KV
names, R1) and the row's content at a save (row obligation 2), `S` is an image at the key's names
(`bkImgAny (srvCKeyγ κ) κ.2.1 S`), at a non-zero index. -/
theorem srvImg_at_save (Hp : mvcc.api.persistent.law (GF := GF)) (Hc : mvcc.api.mvccImage_commitE.law (GF := GF))
    (cl : Cluster) (γA' : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (γw γl : GName)
    (γp : mvcc.KBReal → GName) (κ : SrvCKey) (Sv : Data → IProp GF) (path : GoString)
    (hns : bk.γB.db.ns = backend.dbNs path)
    (hR : rowImgAtSave.law (GF := GF) cl γA' π bk γw γl γp κ Sv) :
    dghostVar (GF := GF) (γp bk) DFrac.discard true ⊢ □ ∀ (S : Data) (X : VData),
      obsInX (GF := GF) bk.γB bk.P (mvcc.api.mvccW bk.gx) (srvLk cl γA' π bk γw γl γp κ) S X -∗ □ Sv S -∗
        |={cmtMask bk}=> obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) (srvLk cl γA' π bk γw γl γp κ) S X ∗
          □ bkImgAny (srvCKeyγ κ) κ.2.1 S ∗ ⌜metaIdxOf S ≠ W64 0⌝ := by
  unfold rowImgAtSave.law at hR
  iintro #Ht
  ihave #hKV := srvIcKVk_law Hp Hc cl π γA' κ.2.1 γw γl γp bk (fun a => monoNatAuthOwn κ.q 1 (uint.nat a)) path hns
    $$ Ht
  iintro !> %S %X Ho #Hsv
  imod hKV $$ %S %X Ho with ⟨Ho, #Hkv⟩
  iunfold srvIcKVk at Hkv
  icases Hkv with ⟨%nm, %γr, %L, %c, %u, -, %hnm, #Hnx, -, #Him⟩
  obtain ⟨⟨hraft, hkv⟩, -⟩ := hnm
  iunfold srvApi.kvNx at Hnx
  icases Hnx with ⟨%A', #HA', %hm⟩
  ihave #HA'' : srvRLogLb κ.2.1.rd.raft A' $$ [HA']
  · rw [← hraft]; iexact HA'
  have hm' : kvModel κ.2.1.rd.kv A' = L := by
    rw [← hm.1]; unfold kvModel; rw [kvFold_congr _ _ hkv.2.1 hkv.2.2.1 hkv.2.2.2.1]
  imod hR $$ %S %X %L %c %u %A' Ho Hsv HA'' %hm' Him with ⟨Ho, #Hrow⟩
  iunfold srvRowImg at Hrow
  icases Hrow with ⟨%A, %m, #HA, %h, #Hrk, #Hca, #Hcw⟩
  obtain ⟨hlen, hrest, hst, htr, hmod, hcr, hne⟩ := h
  imodintro
  iframe Ho
  isplit
  · iintro !>
    iunfold bkImgAny
    iexists (metaIdxOf S), A, m
    iunfold bkImg
    iframe HA Hrk Hca Hcw
    isplit
    · ipureintro; exact ⟨hlen, hrest, hst, htr⟩
    · iexists u
      rw [hmod, hcr]
      iexact Him
  · ipureintro; exact hne

/-- **The restricted `srvLentICk` law** (the draft fix of aasnap's `srvLentIC.law`, at save points): at the member's
lock with the server's row, the client's certificate law `kbIcLawS … (kbRunK γrun κ) (kbIC κ) Sv`, from the KV half,
the two row obligations, the shot (`hShot`, the earlier draft's, `SrvLentICDraft.srvLentICk_of`) and d6's proved floor
half. Published row only (the flag `γp bk` at `true`, `srvIcKVk_law`'s); the pending row's windows are 2b's. -/
theorem srvLentICkS_of (Hp : mvcc.api.persistent.law (GF := GF)) (Hc : mvcc.api.mvccImage_commitE.law (GF := GF))
    (cl : Cluster) (γA' : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (hP : ciKeys bk.P)
    (γw γl : GName) (γp : mvcc.KBReal → GName) (κ : SrvCKey) (γrun : GName) (Sv : Data → IProp GF)
    (path : GoString) (hns : bk.γB.db.ns = backend.dbNs path)
    (hR : rowImgAtSave.law (GF := GF) cl γA' π bk γw γl γp κ Sv)
    (hShot : ⊢ □ ∀ (S : Data) (X : VData),
      obsInX (GF := GF) bk.γB bk.P (mvcc.api.mvccW bk.gx) (srvLk cl γA' π bk γw γl γp κ) S X -∗ ⌜¬ bkPreImage S⌝ -∗
      |={cmtMask bk}=> (obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) (srvLk cl γA' π bk γw γl γp κ) S X ∗
        ∀ Q : IProp GF, (kbRunShot γrun ==∗ kbRunShot γrun ∗ Q) -∗ |={cmtMask bk}=> Q)) :
    dghostVar (GF := GF) (γp bk) DFrac.discard true ⊢
      kbIcLawS bk.γB bk.P (mvcc.api.mvccW bk.gx) (srvLk cl γA' π bk γw γl γp κ) (kbRunK γrun κ) (kbIC κ) Sv := by
  have hF := crashK.kbIcLaw_floor cl γA' π bk.γB bk.P hP (mvcc.api.mvccW bk.gx)
    (srvRow κ.2.1 γw γl γp bk) κ.q
    (fun Dl Dn => iprop(kbRunK γrun κ Dl Dn ∗ monoNatLbOwn κ.q (uint.nat (metaIdxOf Dn))))
    (fun Dl Dn => by iintro ⟨HK, #Hq⟩; iframe HK Hq)
  unfold kbIcLaw at hF
  iintro #Ht
  ihave #hI := srvImg_at_save Hp Hc cl γA' π bk γw γl γp κ Sv path hns hR $$ Ht
  iunfold kbIcLawS
  iintro !> %Dl %Dn %S %X HK Ho #Hsv
  imod hI $$ %S %X Ho Hsv with ⟨Ho, #Himg, %hne⟩
  imod kbRunK_lbq γrun κ Dl Dn $$ HK with ⟨HK, #Hq⟩
  imod hF $$ %Dl %Dn %S %X [HK] Ho with ⟨⟨HK, -⟩, Ho, #⟨%hidx, #HqS⟩⟩
  · dsimp only; iframe HK Hq
  have hpre : ¬ bkPreImage S := fun h => hne (bkPreImage_metaIdxOf h)
  imod hShot $$ %S %X Ho %hpre with ⟨Ho, Huse⟩
  imod Huse $$ %(iprop(kbRunK γrun κ Dl Dn ∗ monoNatLbOwn κ.ph 1)) [HK] with ⟨HK, #Hph1⟩
  · iintro Hs
    imod kbRunK_shotPh γrun κ Dl Dn $$ [HK Hs] with ⟨HK, Hs, #Hl⟩
    · iframe HK Hs
    imodintro
    iframe Hs HK Hl
  imodintro
  iframe HK Ho
  iintro !>
  iunfold kbIC
  iright; iright
  iframe Hph1
  iunfold srvICKc
  iframe Himg HqS
  ipureintro; exact ⟨hidx, fun _ => dbLive_of_metaIdxOf hne⟩

end serverDraft

end bkImage
end EtcdGrove
end Perennial
