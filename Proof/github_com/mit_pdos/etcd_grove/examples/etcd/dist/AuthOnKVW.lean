/- Lean-first (no Rocq counterpart).

**The auth-on view's KV write entries, `Put` and `DeleteRange`** (#84 part 2, AO2 group 2a, `notes/p2-AO.md` §1
and "AO2 group 2a"): the entries `etcdSvcOn Γ mid` will hold at `/etcdserverpb.KV/{Put, DeleteRange}` (not yet in
`etcdSvc`: AO3), each the member's `client.etcd…SpecOnW` text at the view's names (`Γ.kv`, `Γ.kv.rlog`), with
the header bound by `hdrBindV` and the update told the grant **with C2's bound**.

**C2** (option (i), coordinator-E #84 7439488860): a write's grant, told to the caller's update at the commit,
also gives a lower bound of the requested log at the grant's prefix `L`. Without it the client cannot state
`writeCheckedD` (`srvReqLogLb γR L` with `L₀ <+: L` at one `L`; `notes/p2-AO.md`, "(b) The auth-on `Put`
entry"). Since 2026-12-07 `writeGrantG` gives it (`monoListLbOwn γk.rlog L`, from the commit's granted arm in
`ProposeOn`), so the strengthened specs are the member's own: `v3rpc.opGrantT`, `v3rpc.kvOpAuOn`,
`client.etcdPutSpecOnWhyW` (its error told why the request was refused, error reasons 2026-12-22), `client.etcdDeleteSpecOnW`. That a member's handlers meet them is
`Serve_dist.kvWriteC2_law_holds` (`AuthOnKVLawsLinked.lean`).

Both directions, per entry:

- `…_M` (server): a caller of the entry meets the member's strengthened spec (after an update allocating the
  start's floor, `srvStart_free`), under `memberWV`'s `□ (T -∗ False)` and `R1Upd`, the member's names tied to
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

section member
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The serving member supplies these facts to the RPC proofs. The server rules
out TLS authentication and uses its token registry to bind the caller's token
to the committed log. These facts stay local to the server. -/
abbrev memberWV (T : IProp GF) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(□ (T -∗ False) ∗ R1Upd (Γ.au mid) Γ.cl)

end member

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

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-! ## The view's vocabulary for writes -/

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-! ## Server side -/

-- (moved to `SvcOnDefs.lean`, #84 part 2 AO3: the table's entries, heap-free)

/-- **The entry's update meets the member's**, at the member's names tied to the view. -/
theorem kvAu1G_grant_M (ρ : ReqNames) (Γ : DistView) (hk : kvCongr ρ.kv Γ.kv)
    (hh : ρ.kv.hist = Γ.kv.hist) (tok : Option GoString) (f : KVState → KVState) (rq : apply.IRRModel)
    (L₀ : List EntryModel) (Q : KVState → IProp GF) :
    kvAu1G Γ.kv f (writeGrantG Γ.kv (hdrBindV Γ.cl tok) rq L₀) Q ⊢
      kvAu1G ρ.kv f (writeGrantG ρ.kv (hdrBindV Γ.cl tok) rq L₀) Q := by
  rw [kvAu1G_kvCongr hk, funext (writeGrantG_kvCongr hk hh (hdrBindV Γ.cl tok) rq L₀)]

/-- **A member's reply grant gives the view's.** -/
theorem writeGrantVOn_M (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (tok : Option GoString)
    (rq : apply.IRRModel) :
    memberWV T Γ mid ∗ v3rpc.writeGrantOn T E ρ tok rq ⊢ |={⊤}=> writeGrantVOn Γ.cl Γ.kv tok rq := by
  unfold v3rpc.writeGrantOn writeGrantVOn
  iintro ⟨⟨#HT, #HR⟩, %hm, %L, %Hgr, #Hb, -⟩
  imod hdrBindV_of_R1Upd T (Γ.au mid) Γ.cl tok hm ⊤ CoPset.subseteq_top $$ [Hb] with #HbV
  · iframe HT HR; rw [← hM]; iexact Hb
  imodintro
  iexists hm, L
  iframe HbV
  ipureintro; exact (grantedAt_kvCongr hk _ _).1 Hgr

/-- `putReplied` gives `putStOkVOn` (`putAns_st`'s argument, the revision's lower bound left out). -/
theorem putReplied_stOn (hrb : receiptBound GF ≤ 2 ^ 62) (E : apply.AEnv GF) (γr : ReadNames)
    (F : mvcc.Log) (o : OpFull) (Q : KVState → IProp GF) (cid mid : w64) (m : PutRespM) :
    putReplied E γr F o Q cid mid m ⊢ putStOkVOn o Q m := by
  unfold putStOkVOn
  iintro H
  iunfold putReplied at H
  icases H with ⟨%hm, %y, %y', %l, %skip, %Hp, #Hc, -, -, %Hk, ⟨%lt, %Hlease, HQ⟩⟩
  ihave %Hl0 := srvLogCert_logOk _ _ hrb $$ Hc
  have Hl := And.intro Hl0.1 (And.intro Hl0.2.1 (And.intro Hl0.2.2 Hk))
  obtain ⟨hst, hrev, -, -, hprev, -, hlen, hb⟩ := Hp
  have hne : y.log ≠ [] := by intro he; rw [he] at hlen; simp at hlen
  iexists kvStateOf y.log lt
  iframe HQ
  ipureintro
  refine ⟨?_, ?_, ?_, kvLogOk_of_step hst hlen Hl, ?_, Hlease.2⟩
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

/-! ### Why a request was refused -/

/-- The reply update binds the member's principal at the view's committed log. -/
theorem principalBindV_of_T (T : IProp GF) (γa : auth.AuthNames) (cl : Option Cluster) (tok : Option GoString)
    (u : GoString) :
    (□ (T -∗ False) ∗ R1Upd γa cl) ∗
        ((∃ token : GoString, ⌜tok = some token⌝ ∗ auth.tokOk (.on γa) token u) ∨ T) ⊢
      |={⊤}=> principalBindV cl tok u := by
  unfold principalBindV R1Upd
  simp only [auth.tokOk]
  iintro ⟨⟨#HT, #HR⟩, (⟨%tk, %ht, #Hk⟩ | HTt)⟩
  · ihave %Hsh := auth.tokIssued_shape γa tk u $$ Hk
    by_cases hpos : auth.tokIdxPos tk
    · imod HR $$ %⊤ %tk %u %CoPset.subseteq_top Hk %hpos with #Hc
      imodintro; iexists tk
      isplitr
      · ipureintro; exact ht
      iright; iexact Hc
    imodintro; iexists tk
    isplitr
    · ipureintro; exact ht
    ileft; ipureintro; exact ⟨Hsh, hpos⟩
  · iexfalso; iapply HT $$ HTt

/-- **A put's refusal at the view** (`v3rpc.putRefusedD`'s, the principal bound at the committed log). -/
theorem refusalWhyV_of_put (T : IProp GF) [Persistent T] (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView)
    (mid : w64) (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (tok : Option GoString) (o : OpFull) (L₀ : List EntryModel) (d : GoString) :
    memberWV T Γ mid ∗ v3rpc.putRefusedD T E.authMode ρ tok o L₀ d ⊢
      |={⊤}=> refusalWhyV Γ L₀ tok (apply.putPerms o) d := by
  have hlb : ∀ L : List EntryModel, srvReqLogLb (GF := GF) ρ.raft L = monoListLbOwn Γ.kv.rlog L := fun L => by
    unfold srvReqLogLb; rw [hr]
  have hne : go_etcd_io.etcd.cache.v3.permissionDeniedDesc ≠ go_etcd_io.etcd.cache.v3.userEmptyDesc := by decide
  unfold v3rpc.putRefusedD refusalWhyV
  simp only [hlb, kvAuth_kvCongr hk]
  rw [hM]
  iintro ⟨#HW, #Hd, #Hu⟩
  by_cases h1 : d = go_etcd_io.etcd.cache.v3.permissionDeniedDesc
  · ihave ⟨%info, %L, #Hb, #HL, %hp⟩ := Hd $$ %h1
    iunfold principalBound at Hb
    imod principalBindV_of_T T (Γ.au mid) Γ.cl tok info.Username' $$ [$HW $Hb] with #Hbind
    imodintro
    isplitl []
    · iintro -
      unfold permDeniedV authOnV
      iexists info.Username', uint.nat info.Revision', L, L, L
      isplitl []
      · iexact Hbind
      isplitl []
      · iexists L
        iframe HL
        ipureintro; exact ⟨hp.1, hp.2.1⟩
      iframe HL
      ipureintro; exact ⟨hp.1, hp.1, hp.1, hp.2.2⟩
    · iintro %h2
      exact absurd (h1.symm.trans h2) hne
  · imodintro
    isplitl []
    · iintro %h; exact absurd h h1
    iunfold authOnV
    iexact Hu

/-- **Server side of `Put`**: a caller of the entry meets the member's `client.etcdPutSpecOnWhyW` (after an update),
the reply's and the error's continuations under `|={⊤}=>`. -/
theorem etcdPutSpecVOn_M (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) (Γ : DistView)
    (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md o Φ Ψe, memberWV T Γ mid ∗ etcdPutSpecVOn Γ md o Φ Ψe ⊢
      |={⊤}=> client.etcdPutSpecOnWhyW T E ρ cid mid md o (fun m => iprop(|={⊤}=> Φ m))
        (fun d => iprop(|={⊤}=> Ψe d)) := by
  intro md o Φ Ψe
  unfold etcdPutSpecVOn client.etcdPutSpecOnWhyW
  iintro ⟨#HM, %Q, %L₀, #HL0, #HΨe, %Hl, Hau, Hk⟩
  imod (srvStart_free (GF := GF) E ρ.rd) with ⟨-, #HF⟩
  imodintro
  iexists L₀
  isplitr
  · iright; unfold srvReqLogLb; rw [hr]; iexact HL0
  isplitr
  · iintro !> %d #Hw
    by_cases h0 : o.leaseID = W64 0
    · ihave #Hw' := Hw $$ %h0
      imod refusalWhyV_of_put T E ρ Γ mid hM hk hr _ o L₀ d $$ [$HM $Hw'] with #Hv
      imodintro
      iapply HΨe
      iintro -; iexact Hv
    · imodintro
      iapply HΨe
      iintro %h; exact absurd h h0
  iexists []
  isplitr
  · iexact HF
  iexists Q
  isplitr
  · ipureintro; rw [hk.2.2.2.2.2.2.2.2.1]; exact Hl
  isplitl [Hau]
  · unfold v3rpc.kvOpAuOn
    iexists (hdrBindV Γ.cl (auth.mdTokenOf md))
    isplitr
    · iapply hdrBindV_conv_of_R1Upd T E.authMode (Γ.au mid) hM Γ.cl _ $$ HM
    iexists L₀
    isplitr
    · unfold srvReqLogLb; rw [hr]; iexact HL0
    simp only [v3rpc.opGrantG]
    iapply kvAu1G_grant_M ρ Γ hk hh _ _ _ L₀ Q $$ Hau
  iintro %m Hm Hg
  ihave Hs := putReplied_stOn hrb _ _ _ _ _ _ _ _ $$ Hm
  imod writeGrantVOn_M T E ρ Γ mid hM hk _ _ $$ [$HM $Hg] with Hg'
  imodintro
  iapply Hk $$ Hs Hg'

/-- **Server side of `DeleteRange`**: a caller of the entry meets the member's `client.etcdDeleteSpecOnW` (after an
update). -/
theorem etcdDeleteSpecVOn_M (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (E : apply.AEnv GF) (ρ : ReqNames) (cid mid : w64) (Γ : DistView)
    (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) :
    ∀ md o Φ Ψe, memberWV T Γ mid ∗ etcdDeleteSpecVOn Γ md o Φ Ψe ⊢
      |={⊤}=> client.etcdDeleteSpecOnW T E ρ cid mid md o (fun m => iprop(|={⊤}=> Φ m)) Ψe := by
  intro md o Φ Ψe
  unfold etcdDeleteSpecVOn client.etcdDeleteSpecOnW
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
  · unfold v3rpc.kvOpAuOn
    iexists (hdrBindV Γ.cl (auth.mdTokenOf md))
    isplitr
    · iapply hdrBindV_conv_of_R1Upd T E.authMode (Γ.au mid) hM Γ.cl _ $$ HM
    iexists L₀
    isplitr
    · unfold srvReqLogLb; rw [hr]; iexact HL0
    simp only [v3rpc.opGrantG]
    iapply kvAu1G_grant_M ρ Γ hk hh _ _ _ L₀ Q $$ Hau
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
  imod writeGrantVOn_M T E ρ Γ mid hM hk _ _ $$ [$HM $Hg] with Hg'
  imodintro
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
    tokAttV (GF := GF) Γ.cl P om tok ∗ writeGrantG Γ.kv (hdrBindV Γ.cl tok) rq L₀ σ ⊢
      writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ ∗
        writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ := by
  iintro ⟨#Ha, Hg⟩
  ihave #Hg' := writeGrantG_mono_with Γ.kv _ _ rq L₀ σ _
    (fun hm => userOk_of_bindV Γ.cl P om ho tok hm) $$ [Ha Hg]
  · iframe Ha Hg
  isplitl []
  · iexact Hg'
  iexact Hg'

/-- **The stashed grant gives the `authd` write check** at the member that served the call. -/
theorem writeCheckedD_of_GL [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (rq : apply.IRRModel) (L₀ : List EntryModel)
    (σ : KVState) (mid : w64) :
    servedBy (GF := GF) eps Γ mid ∗ writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ ⊢
      writeCheckedD eps Γ γR P rq L₀ := by
  unfold writeGrantG writeCheckedD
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
    tokAttV (GF := GF) Γ.cl P om tok ∗
        kvAu1G Γ.kv f (writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀) Q ⊢
      kvAu1G Γ.kv f (writeGrantG Γ.kv (hdrBindV Γ.cl tok) rq L₀)
        (fun σ => iprop(Q σ ∗ writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) rq L₀ σ)) :=
  kvAu1G_stash Γ.kv f _ _ Q _ _ (fun σ => grantD_of_V Γ P om ho tok rq L₀ σ)

/-- **Client side of `Put`**: `KV_PutOn_dist`'s premises and an attempt's token fact give the entry's
precondition, its reply the axiom's post at the member that served the call. -/
theorem etcdPutSpecVOn_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (md : GrpcMd)
    (o : OpFull) (L₀ : List EntryModel) (Q : KVState → IProp GF) (Ψe : GoString → IProp GF)
    (hl : o.leaseID = W64 0 ∨ Γ.kv.lm = .revocable) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
        writeAuD Γ.kv P (.put o) L₀ Q ⊢
      etcdPutSpecVOn Γ md o (fun m => writePostD eps Γ γR P (irrPut o) L₀ Q
        (fun σ => m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧ kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧
          ¬ σ.leaseMissing o.leaseID)) Ψe := by
  unfold etcdPutSpecVOn writeAuD
  iintro ⟨#HΨe, #Ha, #HL0, #Hau⟩
  iexists (fun σ => iprop(Q σ ∗
    writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrPut o) L₀ σ)), L₀
  isplitr
  · rw [← hr]; iunfold srvReqLogLb at HL0; iexact HL0
  isplitr
  · iintro !> %d -; iapply HΨe
  isplitr
  · ipureintro; exact hl
  isplitl []
  · iapply (kvAu1G_of_D Γ P om ho _ _ _ L₀ Q)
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
  · ipureintro; exact ⟨Hp.1, Hp.2.2.1, Hp.2.2.2.1, Hp.2.2.2.2.2⟩
  iapply (writeCheckedD_of_GL eps Γ γR hr P _ L₀ σ mid)
  iframe Hs Hg

/-- **Client side of `DeleteRange`** (as `etcdPutSpecVOn_D`, `KV_DeleteOn_dist`'s post). -/
theorem etcdDeleteSpecVOn_D [NetProtoGS] (eps : List GoString) (Γ : DistView) (γR : ServerRaftNames)
    (hr : γR.raft.log = Γ.kv.rlog) (P : Option GoString) (om : GrpcMd) (ho : outTokOk P om) (md : GrpcMd)
    (o : OpFull) (L₀ : List EntryModel) (Q : KVState → IProp GF) (Ψe : GoString → IProp GF) :
    (□ ∀ d, Ψe d) ∗ tokAttV Γ.cl P om (auth.mdTokenOf md) ∗ srvReqLogLb γR L₀ ∗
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
    writeGrantG Γ.kv (fun hm => iprop(⌜userOk P hm.username⌝)) (irrDeleteRange o) L₀ σ))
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
