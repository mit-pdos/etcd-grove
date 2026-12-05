/- Lean-first (no Rocq counterpart).

**The auth-on view's KV write entries, `Put` and `DeleteRange`** (#84 part 2, AO2 group 2a, `notes/p2-AO.md` §1
and "AO2 group 2a"): the entries `etcdSvcOn Γ mid` will hold at `/etcdserverpb.KV/{Put, DeleteRange}` (not yet in
`etcdSvc`: AO3), each the member's `client.etcd…SpecOnW` text at the view's names (`Γ.kv`, `Γ.kv.rlog`), with
the header bound by `hdrBindV` and the update told the grant **with C2's bound**.

**C2** (option (i), coordinator-E #84 7439488860): a write's grant, told to the caller's update at the commit,
also gives a lower bound of the requested log at the grant's prefix `L`. Without it the client cannot state
`writeCheckedD` (`srvReqLogLb γR L` with `L₀ <+: L` at one `L`; `notes/p2-AO.md`, "(b) The auth-on `Put`
entry"). `writeGrantG`'s definition is not changed here (that waits with the apply-state invariant on the N3
lead, #84 7439464209):

- `writeGrantGL` is `writeGrantG`'s text with C2's `monoListLbOwn γk.rlog L`; once `writeGrantG` gains it, the
  two are one.
- `opGrantTL`, `kvOpAuOnL`, `etcdPutSpecOnWL`, `etcdDeleteSpecOnWL`: the member's grant, update and specs at
  it. That a member's handlers meet the strengthened specs is the named law `kvWriteC2.law`
  (`AuthOnKVLaws.lean`), AO3's hypothesis; never `writeGrantG ⊢ writeGrantGL`, which is false today.

Both directions, per entry:

- `…_M` (server): a caller of the entry meets the member's strengthened spec (after an update allocating the
  start's floor, `srvStart_free`), under `memberWV`'s `□ (T -∗ False)` and `R1At`, the member's names tied to
  the view (`hM`, `hk`, `hh`, `hr`) and the receipts' bound (`hrb`). No update in the continuation: the reply
  carries no log to convert.
- `…_D` (client): the `KV_{Put,Delete}On_dist` premises (`writeAuD`, `srvReqLogLb γR L₀`, `outTokOk`, `γR.raft.log
  = Γ.kv.rlog`) and an attempt's token fact (`tokAttV`) give the entry's precondition, whose update stashes the
  told grant (`kvAu1G_stash`) so that the reply gives the axiom's post (`writeCheckedD`) at the member that
  served it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnView

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

/-! ## An atomic update's commit, stashing what the committer told -/

open Iris.ProofMode in
/-- **An atomic update whose committer supplies `β'`, which with `P` gives `β` and a way from the commit's
result `Φ` to `Φ'`** (`aupd_post_mono_with`'s, the result changed by what the committer told). -/
theorem aupd_post_stash {PROP : Type _} [BI PROP] [BIAffine PROP] [BIFUpdate PROP] {TA TB : Std.Tele}
    {Eo Ei : CoPset} {α : TA.Arg → PROP} {β β' Φ Φ' : TA.Arg → TB.Arg → PROP} (P : PROP) [Persistent P]
    (h : ∀ x y, P ∗ β' x y ⊢ β x y ∗ (Φ x y -∗ Φ' x y)) :
    P ∗ atomic_update Eo Ei α β Φ ⊢ atomic_update Eo Ei α β' Φ' := by
  change P ∗ atomic_update Eo Ei α β Φ ⊢ bi_greatest_fixpoint (atomic_update_pre Eo Ei α β' Φ') ()
  iintro ⟨#HP, HAU⟩
  iapply greatest_fixpoint_coiter (atomic_update_pre Eo Ei α β' Φ')
    (fun _ => iprop(P ∗ atomic_update Eo Ei α β Φ)) $$ [] [HAU]
  · iintro !> %_ ⟨#HP', H⟩
    unfold atomic_update_pre
    ihave Hacc := aupd_aacc $$ H
    unfold atomic_acc
    imod Hacc with ⟨%x, Hα, Hclose⟩
    imodintro
    iexists x
    iframe Hα
    isplit
    · icases Hclose with ⟨Hc, -⟩
      iintro Hα
      imod Hc $$ Hα with Hc
      imodintro
      ihave Hpair : iprop(P ∗ atomic_update Eo Ei α β Φ) $$ [Hc]
      · iframe HP' Hc
      iexact Hpair
    · iintro %y Hβ
      icases Hclose with ⟨-, Hc⟩
      ihave Hb := h x y $$ [Hβ]
      · iframe HP' Hβ
      icases Hb with ⟨Hb, HW⟩
      imod Hc $$ %y Hb with HΦ
      imodintro
      iapply HW $$ HΦ
  · iframe HP HAU

section kv
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A client's update, its commit keeping a fact `R` of the told grant** (`aupd_post_stash` at `kvAu1G`). -/
theorem kvAu1G_stash (γk : KVNames) (f : KVState → KVState) (G G' Q R : KVState → IProp GF)
    (P : IProp GF) [Persistent P] (h : ∀ σ, P ∗ G' σ ⊢ G σ ∗ R σ) :
    P ∗ kvAu1G (GF := GF) γk f G Q ⊢ kvAu1G γk f G' (fun σ => iprop(Q σ ∗ R σ)) := by
  unfold kvAu1G
  refine aupd_post_stash P (fun x y => ?_)
  rcases x with ⟨σ, ⟨⟩⟩
  simp only [Std.Tele.app]
  iintro ⟨#HP, Hk, Hr, HG⟩
  ihave Hg := h σ $$ [HG]
  · iframe HP HG
  icases Hg with ⟨Hg, HR⟩
  iframe Hk Hr Hg
  iintro HQ
  iframe HQ HR

/-! ## C2: the grant with the requested log's bound -/

/-- **A write's grant with C2's bound** (`writeGrantG`'s text, the requested log `γk.rlog` bounded at the
grant's prefix `L`: option (i), coordinator-E #84 7439488860). -/
def writeGrantGL (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel), Gb hm ∗
    authHistLb γk (admStates γk L) ∗ monoListLbOwn γk.rlog L ∗
    ⌜L₀ <+: L ∧ grantedAt γk (apply.withHeader rq₀ hm) L ∧
      kvStateOf (kvModel γk L) (kvLeases γk L) = σ ∧
      ∀ g, rqRevGrantId γk.lm rq₀ = some g →
        ∀ r ≤ σ.rev, ∀ kv ∈ (σ.at r).kvs, kv.lease ≠ W64 0 → kv.lease ≠ g⌝)

instance writeGrantGL_persistent (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    [∀ hm, Persistent (Gb hm)] (rq₀ : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) :
    Persistent (writeGrantGL γk Gb rq₀ L₀ σ) := by
  unfold writeGrantGL; infer_instance

/-- C2's grant is a grant. -/
theorem writeGrantGL_G (γk : KVNames) (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (L₀ : List EntryModel) (σ : KVState) : writeGrantGL γk Gb rq₀ L₀ σ ⊢ writeGrantG γk Gb rq₀ L₀ σ := by
  unfold writeGrantGL writeGrantG
  iintro ⟨%hm, %L, Hb, #Hh, -, %Hp⟩
  iexists hm, L
  iframe Hb Hh
  ipureintro; exact Hp

/-- `writeGrantGL` at congruent names with the same auth history (`writeGrantG_kvCongr`'s, and `rlog`). -/
theorem writeGrantGL_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (hh : γk.hist = γk'.hist)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel) (L₀ : List EntryModel)
    (σ : KVState) : writeGrantGL (GF := GF) γk Gb rq₀ L₀ σ = writeGrantGL γk' Gb rq₀ L₀ σ := by
  have hlm : γk.lm = γk'.lm := h.2.2.2.2.2.2.2.2.2.1
  have hrl : γk.rlog = γk'.rlog := h.2.2.2.2.2.2.2.1
  unfold writeGrantGL
  simp only [admStates_kvCongr h, authHistLb_hist hh, kvModel_kvCongr h, kvLeases_kvCongr h,
    grantedAt_kvCongr_eq h, hlm, hrl]

/-- `writeGrantGL` told a weaker header bound, under a persistent hypothesis. -/
theorem writeGrantGL_mono_with (γk : KVNames) (Gb Gb' : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) (P : IProp GF) [Persistent P]
    (h : ∀ hm, P ∗ Gb' hm ⊢ Gb hm) :
    P ∗ writeGrantGL γk Gb' rq₀ L₀ σ ⊢ writeGrantGL γk Gb rq₀ L₀ σ := by
  unfold writeGrantGL
  iintro ⟨#HP, %hm, %L, Hb, #Hh, #HL, %Hp⟩
  iexists hm, L
  isplitl [Hb]
  · iapply h $$ [Hb]
    iframe HP Hb
  iframe Hh HL
  ipureintro; exact Hp

/-- **The member's grant with C2's bound** (`v3rpc.opGrantT`'s, at `writeGrantGL`). -/
def opGrantTL (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) :
    KVOp → List EntryModel → KVState → IProp GF
  | .put o, L₀ => writeGrantGL ρ.kv (v3rpc.hdrBoundT T E.authMode tok) (irrPut o) L₀
  | .deleteRange o, L₀ =>
    writeGrantGL ρ.kv (v3rpc.hdrBoundT T E.authMode tok) (irrDeleteRange o) L₀
  | .txn t, L₀ => fun σ => iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
      writeGrantGL ρ.kv (v3rpc.hdrBoundT T E.authMode tok) (irrTxn tw) L₀ σ)
  | .leaseGrant id ttl, L₀ =>
    writeGrantGL ρ.kv (v3rpc.hdrBoundT T E.authMode tok) (irrLeaseGrant id ttl) L₀
  | .leaseRevoke id, L₀ =>
    writeGrantGL ρ.kv (v3rpc.hdrBoundT T E.authMode tok) (irrLeaseRevoke id) L₀
  | _, _ => fun _ => iprop(True)

/-- **The member's write update with C2's bound** (`v3rpc.kvOpAuOn`'s, told `opGrantTL`). -/
def kvOpAuOnL (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (op : KVOp)
    (Q : KVState → IProp GF) : IProp GF :=
  iprop(∃ L₀ : List EntryModel, srvReqLogLb ρ.raft L₀ ∗
    kvAu1G ρ.kv (kvOpStep op) (opGrantTL T E ρ tok op L₀) Q)

/-- **etcd's `Put` with auth on, C2's form** (`client.etcdPutSpecOnW`, the update `kvOpAuOnL`). -/
def etcdPutSpecOnWL (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0 ∨ ρ.kv.lm = .revocable⌝ ∗
        kvOpAuOnL T E ρ (auth.mdTokenOf md) (.put o) Q ∗
        ∀ m : PutRespM, putReplied E ρ.rd F o Q cid mid m -∗
          v3rpc.writeGrantOn T E ρ (auth.mdTokenOf md) (irrPut o) -∗ Φ m)

/-- **etcd's `DeleteRange` with auth on, C2's form** (`client.etcdDeleteSpecOnW`, the update `kvOpAuOnL`). -/
def etcdDeleteSpecOnWL (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcMd → OpFull → (DelRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
      ∃ Q : KVState → IProp GF,
        kvOpAuOnL T E ρ (auth.mdTokenOf md) (.deleteRange o) Q ∗
        ∀ m : DelRespM, deleteReplied E ρ.rd F o Q cid mid m -∗
          v3rpc.writeGrantOn T E ρ (auth.mdTokenOf md) (irrDeleteRange o) -∗ Φ m)

/-- `etcdPutSpecOnWL` at the messages' models (what a run contract holds). -/
def etcdPutSpecOnL (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbPutRequest pbPutResponse :=
  etcdPutSpecOnWL T E ρ cid mid

/-- `etcdDeleteSpecOnWL` at the messages' models. -/
def etcdDeleteSpecOnL (T : IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) :
    GrpcSpecMd (GF := GF) pbDeleteRangeRequest pbDeleteRangeResponse :=
  etcdDeleteSpecOnWL T E ρ cid mid

/-! ## The view's vocabulary for writes -/

/-- **A write's reply grant at the view** (`v3rpc.writeGrantOn` at the view's names: the publication dropped, the
header bound by `hdrBindV`). -/
def writeGrantVOn (γl : GName) (γk : KVNames) (tok : Option GoString) (rq : apply.IRRModel) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜grantedAt γk (apply.withHeader rq hm) L⌝ ∗ hdrBindV γl tok hm)

/-- **A `Put`'s reply at the view** (`putStOkV` without the revision's lower bound, which the auth-on member
does not give). -/
def putStOkVOn (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) : IProp GF :=
  iprop(∃ σ : KVState, Q σ ∗ ⌜m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧
    m.prev = (if o.base.prevKV then (σ.store.lookup o.key).map (KVRec.toKv o.key) else none) ∧
    kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧ kvLogOk (kvOpStep (.put o) σ)⌝)

/-! ## The entries -/

/-- **The auth-on `KV/Put` entry of `Γ`** (`client.etcdPutSpecOnW` at the view; the update told C2's grant). -/
def etcdPutSpecVOn (Γ : DistView) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0 ∨ Γ.kv.lm = .revocable⌝ ∗
      (∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
        kvAu1G Γ.kv (kvOpStep (.put o))
          (writeGrantGL Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrPut o) L₀) Q) ∗
      ∀ m : PutRespM, putStOkVOn o Q m -∗
        writeGrantVOn Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrPut o) -∗ Φ m)

/-- **The auth-on `KV/DeleteRange` entry of `Γ`** (`client.etcdDeleteSpecOnW` at the view; the update told
C2's grant). -/
def etcdDeleteSpecVOn (Γ : DistView) :
    GrpcMd → OpFull → (DelRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : KVState → IProp GF,
      (∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
        kvAu1G Γ.kv (kvOpStep (.deleteRange o))
          (writeGrantGL Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrDeleteRange o) L₀) Q) ∗
      ∀ m : DelRespM, delStOkV o Q m -∗
        writeGrantVOn Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrDeleteRange o) -∗ Φ m)

/-! ## Server side -/

/-- The member facts the write entries' server side takes (persistent). -/
abbrev memberWV (T : IProp GF) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(□ (T -∗ False) ∗ R1At (Γ.au mid) Γ.kv.rlog)

/-- **The entry's update meets the member's** (C2's form), at the member's names tied to the view. -/
theorem kvAu1G_grant_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (tok : Option GoString) (f : KVState → KVState) (rq : apply.IRRModel) (L₀ : List EntryModel)
    (Q : KVState → IProp GF) :
    memberWV T Γ mid ∗ kvAu1G Γ.kv f (writeGrantGL Γ.kv (hdrBindV Γ.kv.rlog tok) rq L₀) Q ⊢
      kvAu1G ρ.kv f (writeGrantGL ρ.kv (v3rpc.hdrBoundT T E.authMode tok) rq L₀) Q := by
  rw [kvAu1G_kvCongr hk]
  have he : writeGrantGL (GF := GF) ρ.kv (v3rpc.hdrBoundT T E.authMode tok) rq L₀ =
      writeGrantGL Γ.kv (v3rpc.hdrBoundT T E.authMode tok) rq L₀ :=
    funext (writeGrantGL_kvCongr hk hh _ rq L₀)
  rw [he]
  refine kvAu1G_mono_with Γ.kv f _ _ Q _ (fun σ => ?_)
  exact writeGrantGL_mono_with Γ.kv _ _ rq L₀ σ _
    (fun hm => hdrBindV_of_T T E.authMode (Γ.au mid) hM Γ.kv.rlog tok hm)

/-- **A member's reply grant gives the view's.** -/
theorem writeGrantVOn_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (tok : Option GoString)
    (rq : apply.IRRModel) :
    memberWV T Γ mid ∗ v3rpc.writeGrantOn T E ρ tok rq ⊢ writeGrantVOn Γ.kv.rlog Γ.kv tok rq := by
  unfold v3rpc.writeGrantOn writeGrantVOn
  iintro ⟨⟨#HT, #HR⟩, %hm, %L, %Hgr, #Hb, -⟩
  iexists hm, L
  isplitr
  · ipureintro; exact (grantedAt_kvCongr hk _ _).1 Hgr
  iapply (hdrBindV_of_T T E.authMode (Γ.au mid) hM Γ.kv.rlog tok hm)
  isplitl []
  · iframe HT HR
  iexact Hb

/-- `putReplied` gives `putStOkVOn` (`putAns_st`'s argument, the revision's lower bound left out). -/
theorem putReplied_stOn (hrb : receiptBound GF ≤ 2 ^ 62) (E : apply.AEnv GF) (γr : ReadNames)
    (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF) (cid mid : w64) (m : PutRespM) :
    putReplied E γr F o Q cid mid m ⊢ putStOkVOn o Q m := by
  unfold putStOkVOn
  iintro H
  iunfold putReplied at H
  icases H with ⟨%hm, %y, %y', %l, %skip, %Hp, #Hc, -, -, %Hk, ⟨%lt, -, HQ⟩⟩
  ihave %Hl0 := srvLogCert_logOk _ _ hrb $$ Hc
  have Hl := And.intro Hl0.1 (And.intro Hl0.2.1 (And.intro Hl0.2.2 Hk))
  obtain ⟨hst, hrev, -, -, hprev, -, hlen, hb⟩ := Hp
  have hne : y.log ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  iexists kvStateOf y.log lt
  iframe HQ
  ipureintro
  refine ⟨?_, ?_, ?_, kvLogOk_of_step hst hlen Hl, ?_⟩
  · rw [hrev, kvStateOf_rev_succ _ hlen]
  · rw [hprev, ← findKey_kvs, ← kvStateOf_kvs]; rfl
  · unfold kvRevFits; rw [kvStateOf_rev]; omega
  · have hlog := kvs_put_applied_log o hm y y' l skip hst
    simp only [kvOpStep]
    split
    · exact kvLogOk_of_step hst hlen Hl
    split
    · exact kvLogOk_of_step hst hlen Hl
    · rw [kvStateOf_kvs]
      refine kvLogOk_commit _ ?_ hne Hl
      rw [hlog, mvcc.commitLog, if_neg (List.cons_ne_nil _ _)]
      exact List.prefix_refl _

/-- **Server side of `Put`**: a caller of the entry meets the member's `etcdPutSpecOnWL` (after an update). -/
theorem etcdPutSpecVOn_M (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) (Γ : DistView)
    (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md o Φ Ψe, memberWV T Γ mid ∗ etcdPutSpecVOn Γ md o Φ Ψe ⊢
      |==> etcdPutSpecOnWL T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdPutSpecVOn etcdPutSpecOnWL
  iintro ⟨#HM, #HΨe, %Q, %Hl, ⟨%L₀, #HL0, Hau⟩, Hk⟩
  imod (srvStart_free (GF := GF) E ρ.rd) with ⟨-, #HF⟩
  imodintro
  isplitr
  · iexact HΨe
  iexists []
  isplitr
  · iexact HF
  iexists Q
  isplitr
  · ipureintro; rw [hk.2.2.2.2.2.2.2.2.2.1]; exact Hl
  isplitl [Hau]
  · unfold kvOpAuOnL
    iexists L₀
    isplitr
    · unfold srvReqLogLb; rw [hr]; iexact HL0
    simp only [opGrantTL]
    iapply (kvAu1G_grant_M T E ρ Γ mid hM hk hh _ _ _ L₀ Q)
    iframe HM Hau
  iintro %m Hm Hg
  ihave Hs := putReplied_stOn hrb _ _ _ _ _ _ _ _ $$ Hm
  ihave Hg' := writeGrantVOn_M T E ρ Γ mid hM hk _ _ $$ [HM Hg]
  · iframe HM Hg
  iapply Hk $$ Hs Hg'

/-- **Server side of `DeleteRange`**: a caller of the entry meets the member's `etcdDeleteSpecOnWL` (after an
update). -/
theorem etcdDeleteSpecVOn_M (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) (Γ : DistView)
    (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md o Φ Ψe, memberWV T Γ mid ∗ etcdDeleteSpecVOn Γ md o Φ Ψe ⊢
      |==> etcdDeleteSpecOnWL T E ρ cid mid md o Φ Ψe := by
  intro md o Φ Ψe
  unfold etcdDeleteSpecVOn etcdDeleteSpecOnWL
  iintro ⟨#HM, #HΨe, %Q, ⟨%L₀, #HL0, Hau⟩, Hk⟩
  imod (srvStart_free (GF := GF) E ρ.rd) with ⟨-, #HF⟩
  imodintro
  isplitr
  · iexact HΨe
  iexists []
  isplitr
  · iexact HF
  iexists Q
  isplitl [Hau]
  · unfold kvOpAuOnL
    iexists L₀
    isplitr
    · unfold srvReqLogLb; rw [hr]; iexact HL0
    simp only [opGrantTL]
    iapply (kvAu1G_grant_M T E ρ Γ mid hM hk hh _ _ _ L₀ Q)
    iframe HM Hau
  iintro %m Hm Hg
  ihave Hs : delStOkV o Q m $$ [Hm]
  · iapply (delStOk_V o Q m)
    iapply (delAns_st hrb [srvV E ρ.rd cid mid] [] o Q m)
    iunfold delAns
    iexists srvV E ρ.rd cid mid
    simp only [srvV]
    isplitr
    · ipureintro; exact List.mem_singleton_self _
    iexact Hm
  ihave Hg' := writeGrantVOn_M T E ρ Γ mid hM hk _ _ $$ [HM Hg]
  · iframe HM Hg
  iapply Hk $$ Hs Hg'

/-! ## Client side -/

/-- **The `authd` write post at any member that served the call**, for the reply's facts `S σ` at the state
`σ` the update fired at. -/
def writePostD [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames) (P : Option GoString)
    (rq : apply.IRRModel) (L₀ : List EntryModel) (Q : KVState → IProp GF) (S : KVState → Prop) : IProp GF :=
  iprop(∀ mid : w64, servedBy eps Γ mid -∗ ∃ σ : KVState, Q σ ∗ ⌜S σ⌝ ∗ writeCheckedD eps Γ γR P rq L₀)

/-- **The told grant at the view, in the client's terms**: C2's grant at the view's binding gives the
`authd` update's grant (`opGrantD`'s) and the one it stashes, at `userOk P`. -/
theorem grantD_of_V (Γ : DistView) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (tok : Option GoString) (rq : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) :
    tokAttV (GF := GF) Γ.kv.rlog P om tok ∗ writeGrantGL Γ.kv (hdrBindV Γ.kv.rlog tok) rq L₀ σ ⊢
      writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ ∗
        writeGrantGL Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ := by
  iintro ⟨#Ha, Hg⟩
  ihave #Hg' := writeGrantGL_mono_with Γ.kv _ _ rq L₀ σ _
    (fun hm => userOk_of_bindV Γ.kv.rlog P om ho tok hm) $$ [Ha Hg]
  · iframe Ha Hg
  isplitl []
  · iapply writeGrantGL_G $$ Hg'
  iexact Hg'

/-- **The stashed grant gives the `authd` write check** at the member that served the call. -/
theorem writeCheckedD_of_GL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (rq : apply.IRRModel) (L₀ : List EntryModel)
    (σ : KVState) (mid : w64) :
    servedBy (GF := GF) eps Γ mid ∗ writeGrantGL Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ ⊢
      writeCheckedD eps Γ γR P rq L₀ := by
  unfold writeGrantGL writeCheckedD
  iintro ⟨Hs, %hm, %L, %Hu, #Hh, #HL, %Hp⟩
  iexists mid, hm, L
  iframe Hs Hh
  isplitl []
  · unfold srvReqLogLb; rw [hr]; iexact HL
  ipureintro; exact ⟨Hp.1, Hu, Hp.2.1⟩

/-- **The entry's update from the `authd` write update**, its commit stashing the told grant. -/
theorem kvAu1G_of_D (Γ : DistView) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om)
    (tok : Option GoString) (f : KVState → KVState) (rq : apply.IRRModel) (L₀ : List EntryModel)
    (Q : KVState → IProp GF) :
    tokAttV (GF := GF) Γ.kv.rlog P om tok ∗
        kvAu1G Γ.kv f (writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀) Q ⊢
      kvAu1G Γ.kv f (writeGrantGL Γ.kv (hdrBindV Γ.kv.rlog tok) rq L₀)
        (fun σ => iprop(Q σ ∗ writeGrantGL Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ)) :=
  kvAu1G_stash Γ.kv f _ _ Q _ _ (fun σ => grantD_of_V Γ P om ho tok rq L₀ σ)

/-- **Client side of `Put`**: `KV_PutOn_dist`'s premises and an attempt's token fact give the entry's
precondition, its reply the axiom's post at the member that served the call. -/
theorem etcdPutSpecVOn_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (md : GrpcMd)
    (o : OpFull) (L₀ : List EntryModel) (Q : KVState → IProp GF) (Ψe : GoString → IProp GF)
    (hl : o.leaseID = W64 0 ∨ Γ.kv.lm = .revocable) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        writeAuD Γ.kv P (.put o) L₀ Q ⊢
      etcdPutSpecVOn Γ md o (fun m => writePostD eps Γ γR P (irrPut o) L₀ Q
        (fun σ => m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧ kvRevFits (σ.rev + 1) ∧ kvLogOk σ)) Ψe := by
  unfold etcdPutSpecVOn writeAuD
  iintro ⟨#HΨe, #Ha, #HL0, #Hau⟩
  isplitr
  · iexact HΨe
  iexists (fun σ => iprop(Q σ ∗
    writeGrantGL Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrPut o) L₀ σ))
  isplitr
  · ipureintro; exact hl
  isplitl []
  · iexists L₀
    isplitr
    · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
    iapply (kvAu1G_of_D Γ P om ho _ _ _ L₀ Q)
    iframe Ha
    simp only [opGrantD]
    iexact Hau
  iintro %m Hm -
  unfold writePostD putStOkVOn
  iintro %mid Hs
  icases Hm with ⟨%σ, ⟨HQ, #Hg⟩, %Hp⟩
  iexists σ
  iframe HQ
  isplitr
  · ipureintro; exact ⟨Hp.1, Hp.2.2.1, Hp.2.2.2.1⟩
  iapply (writeCheckedD_of_GL eps Γ γR hr P _ L₀ σ mid)
  iframe Hs Hg

/-- **Client side of `DeleteRange`** (as `etcdPutSpecVOn_D`, `KV_DeleteOn_dist`'s post). -/
theorem etcdDeleteSpecVOn_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (md : GrpcMd)
    (o : OpFull) (L₀ : List EntryModel) (Q : KVState → IProp GF) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.kv.rlog P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        writeAuD Γ.kv P (.deleteRange o) L₀ Q ⊢
      etcdDeleteSpecVOn Γ md o (fun m => writePostD eps Γ γR P (irrDeleteRange o) L₀ Q
        (fun σ => m.deleted = W64 ((rangeIn σ.kvs o).length : Int) ∧
          m.prevs = (if o.base.prevKV then rangeIn σ.kvs o else []) ∧
          m.hdr.revision = W64 ((kvOpStep (.deleteRange o) σ).rev : Int) ∧ kvRevFits (σ.rev + 1) ∧
          kvLogOk σ ∧ kvLogOk (kvOpStep (.deleteRange o) σ))) Ψe := by
  unfold etcdDeleteSpecVOn writeAuD
  iintro ⟨#HΨe, #Ha, #HL0, #Hau⟩
  isplitr
  · iexact HΨe
  iexists (fun σ => iprop(Q σ ∗
    writeGrantGL Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrDeleteRange o) L₀ σ))
  isplitl []
  · iexists L₀
    isplitr
    · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
    iapply (kvAu1G_of_D Γ P om ho _ _ _ L₀ Q)
    iframe Ha
    simp only [opGrantD]
    iexact Hau
  iintro %m Hm -
  unfold writePostD delStOkV
  iintro %mid Hs
  icases Hm with ⟨%σ, ⟨HQ, #Hg⟩, %Hp⟩
  iexists σ
  iframe HQ
  isplitr
  · ipureintro; exact Hp
  iapply (writeCheckedD_of_GL eps Γ γR hr P _ L₀ σ mid)
  iframe Hs Hg

end kv

end authon
end etcd_dist
end EtcdGrove
end Perennial
