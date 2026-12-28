/- A successful lease grant carries its committed entry and the lease table at
that prefix. The table contains the requested TTL for revocable grants, whose
ids occur at most once. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseReqOn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseGrant

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

private theorem grant_prefix_table (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (id ttl : w64) (hm : apply.HeaderModel) (hid : id ≠ W64 0) (htt : sint.Z ttl ≤ maxLeaseTTL)
    (hc : uint.Z γk.c0 < uint.Z e.index) (hch : γk.ch0 = apply.alarmChain true false false)
    (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some (apply.withHeader (irrLeaseGrant id ttl) hm))
    (hnd : γk.lm = .revocable → (srvGrantLog (L ++ [e])).Nodup) (hcap : capEntry γk.c0 (kvAlarms γk.c0 L) e = e) :
    id ∈ (kvLeases γk (L ++ [e])).ids ∧
      (γk.lm = .revocable → (id,ttl) ∈ kvLeases γk (L ++ [e])) := by
  let rq := apply.withHeader (irrLeaseGrant id ttl) hm
  have hk : apply.dispatchKind rq = .leaseGrant := rfl
  have hg : rq.leaseGrant = some ⟨id, ttl⟩ := rfl
  have hT : kvLeases γk (L ++ [e]) = backendTable rq (kvLeases γk L) := by
    rw [kvLeasesOn_snoc _ _ _ (not_revokeSkipped_of_dec hdec (by change apply.dispatchKind rq ≠ _; rw [hk]; decide)) hcap,
      kvEntryOn_of_granted _ _ _ e rq hdec rfl
        (fun h => by rw [hk] at h; cases h)]
    simp only
    rw [hch, kvTable_alarmChain_on, kvTable_base _ _ _ rq ht hd hdec hc]
    rfl
  rw [hT]
  unfold backendTable
  rw [hk, hg]
  simp only
  by_cases hin : id ∈ (kvLeases γk L).ids
  · rw [ite_eq_right (fun h => h.2.2 hin)]
    refine ⟨hin, fun hr => ?_⟩
    have he : entryRevGrantId .revocable e = some id := by
      unfold entryRevGrantId
      rw [ite_eq_left ht, hdec]
      rfl
    have hg' : id ∈ srvGrantLog L := by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hin
      unfold kvLeases kvFold at hq
      rcases kvRaftOfOn_table_mem _ _ _ _ q hq with h | h
      · cases h
      exact srvGrantLog_kvMaskFrom h
    have hn : (srvGrantLog L ++ [id]).Nodup := by
      have h := hnd hr
      unfold srvGrantLog logRevGrantIds at h ⊢
      simpa [List.filter_append, List.filterMap_append, hd, he] using h
    exact False.elim ((List.pairwise_append.1 hn).2.2 id hg' id (List.mem_singleton_self _) rfl)
  · rw [ite_eq_left ⟨hid, htt, hin⟩]
    have h : (id,ttl) ∈ kvLeases γk L ++ [(id,ttl)] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    exact ⟨List.mem_map.2 ⟨_, h, rfl⟩, fun _ => h⟩

variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

def grantReceipt (E : apply.AEnv GF) (ρ : ReqNames) (id ttl : w64) : IProp GF :=
  iprop(∃ P : List EntryModel, srvRLogLb ρ.raft P ∗
    ⌜plainLogOn ρ.kv.lm P ∧ (ρ.kv.lm = .revocable → (srvGrantLog P).Nodup) ∧
      id ∈ (kvLeases ρ.kv P).ids ∧ (ρ.kv.lm = .revocable → (id, ttl) ∈ kvLeases ρ.kv P)⌝ ∗
    leasePublished E (kvLeases ρ.kv P) P)

instance grantReceipt_persistent (E : apply.AEnv GF) (ρ : ReqNames) (id ttl : w64) :
    Persistent (grantReceipt (GF := GF) E ρ id ttl) := by
  unfold grantReceipt; infer_instance

theorem grantReceipt_of_pub (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (on : Bool)
    (id ttl : w64) (hm : apply.HeaderModel) (L : List EntryModel)
    (hid : id ≠ W64 0) (htt : sint.Z ttl ≤ maxLeaseTTL)
    (hnc : ¬ cappedAt ρ.kv (apply.withHeader (irrLeaseGrant id ttl) hm) L) :
    isServerReqM on s E ρ ∗ pubAfterM on E ρ (apply.withHeader (irrLeaseGrant id ttl) hm) L ⊢
      |={⊤}=> grantReceipt E ρ id ttl := by
  iintro ⟨#Hreq, #Hpub⟩
  ihave #Hkv := isServerReqM_kvInv _ s E ρ $$ Hreq
  ihave #Hr : srvRaftLogInv (GF := GF) ρ.raft $$ []
  · iunfold isServerReqM at Hreq
    icases Hreq with ⟨⟨%v, #Hf⟩, -⟩
    iunfold srvReqFieldsAtM at Hf
    icases Hf with ⟨-, -, -, -, #Hn, -⟩
    iunfold srvRaftNode at Hn
    icases Hn with ⟨%n, -, #Hp⟩
    iunfold raftPropose at Hp
    icases Hp with ⟨%ni, -, #Hr, -⟩
    iexact Hr
  ihave ⟨%e, #HB, %he, #Hls⟩ : iprop(∃ e : EntryModel, srvRLogLb ρ.raft (L ++ [e]) ∗
      ⌜e.typ = W32 0 ∧ e.data ≠ [] ∧ apply.irrDecode e.data = some (apply.withHeader (irrLeaseGrant id ttl) hm)⌝ ∗
      leasePublished E (kvLeases ρ.kv (L ++ [e])) (L ++ [e])) $$ []
  · cases on
    · iunfold pubAfterM at Hpub
      icases Hpub with ⟨%e, #HB, %he, #Hls, -⟩
      iexists e; iframe HB Hls; ipureintro; exact he
    · iunfold pubAfterM at Hpub
      icases Hpub with ⟨%e, #HB, %he, -, #Hls, -⟩
      iexists e; iframe HB Hls; ipureintro; exact he
  imod kv_log_plain_on ρ.raft ρ.kv (L ++ [e]) $$ Hkv Hr HB with %hp
  imod kv_grantLog_nodup_on ρ.raft ρ.kv (L ++ [e]) $$ Hkv Hr HB with %hn
  ihave %hidx := srvRLogLb_idx ρ.raft (L ++ [e]) $$ HB
  iunfold kvInv at Hkv
  icases Hkv with ⟨#Hinv, -⟩
  have HkvM : (↑kvMainN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%M, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists M; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iunfold grantReceipt
  iexists L ++ [e]
  iframe HB Hls
  ipureintro
  have hc := srvIdxOkW_above _ _ _ hidx Hok.2.2.2.1 e (by simp)
  exact ⟨hp.1, hn, grant_prefix_table ρ.kv L e id ttl hm hid htt hc hp.2.2 he.1 he.2.1 he.2.2 hn
    (capEntry_of_not_cappedAt ρ.kv _ L e he.2.2 hnc)⟩

/-- A caller may supply a log prefix before the grant id is chosen. The
server compares its unused id with this prefix before proposing. The empty
prefix recovers the ordinary observation in every mode. -/
def grantObserve (E : apply.AEnv GF) (ρ : ReqNames) (G : w64 × w64 → w64 → IProp GF)
    (m : w64 × w64) : IProp GF :=
  iprop(∃ P : List EntryModel,
    (⌜P = []⌝ ∨ (⌜ρ.kv.lm = .revocable⌝ ∗ monoListLbOwn ρ.kv.rlog P)) ∗
    □ ∀ id : w64, ⌜id ∉ srvGrantLog P⌝ -∗ grantReceipt E ρ id m.1 -∗
    notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ G m id)

instance grantObserve_persistent (E : apply.AEnv GF) (ρ : ReqNames)
    (G : w64 × w64 → w64 → IProp GF) (m : w64 × w64) : Persistent (grantObserve E ρ G m) := by
  unfold grantObserve; infer_instance

/-- The ordinary grant contract with a caller-selected observation of its committed
entry. The update runs in this member generation, before the reply is sent. -/
abbrev EtcdServer.LeaseGrant.specAt (G : w64 × w64 → w64 → IProp GF) : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (r : Loc) (ttl id0 : w64) (Q : w64 → KVState → IProp GF) (n : Nat) (oτ0 : Option Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜srvGrantsLeases E ρ ∧ (ρ.rd.kv.lm = .revocable → id0 = W64 0)⌝ ∗
      isServerReqM ρ.kv.au s E ρ ∗ srvAuthAt s E ∗ auth.authPubLbM E.authMode n ∗
      srvLeadTimeReader s ∗ E.RD ∗ □ (|==> idCred ρ.ids 1) ∗
      context.isContext ctx cd ∗ context.libCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      □ (⌜ρ.kv.au = false⌝ → ∀ i : Nat, auth.enabledVerdictFrom E.authMode i true ={⊤}=∗ False) ∗
      trace.spanCtxOk ctx ∗ context.startTimeOk ctx ∗
      leaseGrantReqOwn r ttl id0 ∗
      leaseGrantPermitM ρ.kv.au ρ.raft ρ.kv (hdrBoundM true s E tok) ttl Q ∗ realTimeLbKO ρ.kv oτ0 ∗
      grantObserve E ρ G (ttl,id0) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"LeaseGrant"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); srvLeadTimeReader s ∗ E.RD ∗
      ((⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ leaseGrantedResp E resp ttl ∗
          authedOutB s E.authMode tok GoInterface.nil ∗
          authedFrom s E.authMode n tok ∗
          (∃ gid : w64, structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ gid ∗ G (ttl,id0) gid) ∗
          leaseGrantResM ρ.kv.au s E ρ tok ttl resp Q ∗
          (⌜ρ.kv.lm = .revocable⌝ -∗ ∃ (gid t c : w64),
            structFieldRef etcdserverpb.LeaseGrantResponse go!"ID" resp ↦□ gid ∗
            structFieldRef etcdserverpb.LeaseGrantResponse go!"TTL" resp ↦□ t ∗ grantedOnceK ρ.kv gid ∗
            (∀ τ0 : Nat, ⌜oτ0 = some τ0⌝ -∗ validUntilUnderK ρ.kv gid c (promiseUntilK ((τ0 : Nat) : Rat) t)))) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err)) }}

end Perennial.EtcdGrove
