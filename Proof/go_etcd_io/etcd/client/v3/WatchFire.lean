/-
**A watch's read update, fired** (D47, 2026-10-26). Lean-first (no Rocq counterpart).

* (G2's follow-up, 2026-10-30) the firing itself is the server's law `srvKVCoreM_fire` (until then
  `watch_fire` here, auth off only): with the server's KV core in either auth mode, the caller's
  persistent read update of the KV state fires at the committed state, whose log extends a
  witnessed log `L` (strict M1: `srvKVFacts_fire`, at a member's certified lower bound `histLb`,
  which extends to a witnessed one by `srvKVFacts`' tie; `srvKVFacts_fire0`, at some witnessed
  log, in place of the start log's seal).
* `raw_to_state`: a response at the server's level (`client.rawRespOk`: its events a watched
  log's) is a read of the state (`watchStateRespOk`): the update fires at the watched log (some
  witnessed log if none), and the state's events are the log's (`rangeEvents_kvStateOf`,
  `rangeLogEvents_prefix`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.WatchStateDefs
public import Proof.go_etcd_io.etcd.client.v3.WatchContent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## A response at the server's level, as a read of the state -/

section convert
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

open Iris.ProofMode

/-- The delivered events of a watched log's events, their key-values fixed, are the events. -/
theorem eventsIs_of_fixed (evs : List mvcc.EvM) (kvs : List Loc) (hkl : kvs.length = evs.length) :
    □ (∀ (k : Nat) (ev : mvcc.EvM) (kv : Loc), ⌜evs[k]? = some ev⌝ → ⌜kvs[k]? = some kv⌝ →
        v3rpc.watchKvRd (GF := GF) kv ev.kv) ⊢
      eventsIs (List.zipWith client.evModelOf evs kvs) evs := by
  iintro #Hkv
  unfold eventsIs
  isplitr
  · ipureintro; simp [hkl]
  iintro !> %i %e %ev %he %hev
  cases hk : kvs[i]? with
  | none => simp [List.getElem?_zipWith, hev, hk] at he
  | some kv =>
    simp [List.getElem?_zipWith, hev, hk] at he
    subst he
    ihave #Hf := Hkv $$ %i %ev %kv %hev %hk
    ihave ⟨#Hv, -⟩ := client.watchKvRd_facts kv ev.kv $$ Hf
    unfold eventIs client.evModelOf
    iframe Hv
    ipureintro
    exact ⟨by unfold mvcc.evType; rfl, rfl, rfl⟩

/-- The same, of events read up to their pointers. -/
theorem eventsIs_of_erase (es : List EvModel) (evs : List mvcc.EvM) (kvs : List Loc)
    (hkl : kvs.length = evs.length)
    (he : es.map EvModel.erasePk = List.zipWith client.evModelOf evs kvs) :
    □ (∀ (k : Nat) (ev : mvcc.EvM) (kv : Loc), ⌜evs[k]? = some ev⌝ → ⌜kvs[k]? = some kv⌝ →
        v3rpc.watchKvRd (GF := GF) kv ev.kv) ⊢ eventsIs es evs := by
  iintro #Hkv
  ihave #H := eventsIs_of_fixed evs kvs hkl $$ Hkv
  unfold eventsIs
  icases H with ⟨%Hl, #H⟩
  isplitr
  · ipureintro
    have := congrArg List.length he; simp only [List.length_map] at this; rw [this]; exact Hl
  iintro !> %i %e %ev %hi %hev
  have h2 : (List.zipWith client.evModelOf evs kvs)[i]? = some e.erasePk := by
    rw [← he, List.getElem?_map, hi]; rfl
  ihave #Hi := H $$ %i %e.erasePk %ev %h2 %hev
  irevert Hi
  rw [show eventIs (GF := GF) e.erasePk ev = eventIs e ev from rfl]
  iintro #Hi
  iexact Hi

/-- **A pointer at the server's level, as a read of a longer log's state** (k8s 7f-3c): the key's
record at the revision before the event's in a watched log `L` is the one in the state of a log
`C` extending it. -/
theorem prevKvLogOk_state (o : OpFull) (L C : mvcc.Log) {lt : LeaseTable} (hLC : L <+: C) (ev : mvcc.EvM)
    (pk : Loc) (hj : sint.nat ev.kv.modRev - 1 < L.length) :
    client.prevKvLogOk (GF := GF) o L ev pk ⊢ prevKvOk o (kvStateOf C lt) ev pk := by
  unfold client.prevKvLogOk prevKvOk
  split
  · iintro (%h | ⟨%kv, %H, #Hkv⟩)
    · ileft; ipureintro; exact h
    obtain ⟨hnc, hf⟩ := H
    have hCl := hLC.length_le
    have hst : mvcc.stateAt L (sint.nat ev.kv.modRev - 1) =
        mvcc.stateAt C (sint.nat ev.kv.modRev - 1) := v3rpc.stateAt_prefix hLC hj
    have hat : (kvStateOf C lt).at (sint.nat ev.kv.modRev - 1) =
        storeOf (mvcc.stateAt C (sint.nat ev.kv.modRev - 1)) := kvStateOf_at C _ (by omega)
    have hk := findKey_key hf
    iright
    iexists KVRec.ofKv kv
    ihave ⟨#Hv, -⟩ := client.watchKvRd_facts pk kv $$ Hkv
    isplitr
    · ipureintro
      refine ⟨hnc, ?_⟩
      rw [hat]
      show (storeOf _).lookup _ = _
      rw [storeOf_lookup, ← hst, hf]; rfl
    have hkv : KVRec.toKv ev.kv.key (KVRec.ofKv kv) = kv := by rw [← hk]; rfl
    rw [hkv]; iexact Hv
  · iintro %h; ipureintro; exact h

theorem rangeEvents_same (σ : KVState) (o : OpFull) (lo : Nat) : σ.rangeEvents o lo lo = [] := by
  unfold KVState.rangeEvents; simp

/-- **The server's KV core in a mode has its witness at the mode's model** (`E.Nx` is
`srvApi.kvNx γr`: `kvNxOff`/`kvNxOn` at the start auth state, by definition). -/
theorem srvKVCoreM_Nx (on : Bool) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVCore E γr ⊢ ⌜E.Nx = srvApi.kvNx γr⌝ := by
  rw [srvKVCoreM_true]
  iintro #H
  icases H with ⟨-, -, -, -, -, %h⟩
  ipureintro; rw [h]; rfl

/-- **Some log has the server's witness** (the KV model of a committed raft log the KV
certificates' invariant holds), at which a read update can fire (in place of mvcc's start-log
seal `idxSealed [[], []]`). -/
theorem srvKVCoreM_someNx (on : Bool) (E : apply.AEnv GF) (γr : ReadNames) :
    srvKVCore E γr ⊢ |={⊤}=> ∃ L : mvcc.Log, E.Nx L := by
  iintro #H
  ihave %HNx := srvKVCoreM_Nx on E γr $$ H
  rw [HNx]
  rw [srvKVCoreM_true]
  icases H with ⟨#HkI, #Hci, #HrI, -⟩
  iunfold kvCertInv at Hci
  imod inv_acc (E := ⊤) (show ↑kvcN ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hci
    with ⟨Hi, Hclose⟩
  icases Hi with ⟨%C, %hi, %Lb, >HC, >Hhi', >#HLb, >%Hok⟩
  imod Hclose $$ [HC Hhi'] with -
  · inext; iexists C, hi, Lb; iframe HC Hhi' HLb; ipureintro; exact Hok
  imod (kvInvOn_keysA γr Lb) $$ HkI HrI HLb with %Hk
  imodintro
  iexists kvModel γr.kv Lb
  iunfold srvApi.kvNx
  iexists Lb
  iframe HLb
  ipureintro; exact ⟨rfl, Hk⟩

/-- **A member's read update fires at a watched log** (strict M1, `srvKVFacts`' ties): the
member's certified lower bound `L` extends to a witnessed log (`srvApi.histLb`'s), at which the
caller's update fires (`srvKVCoreM_fire`), at the state of a log `C` extending `L`. -/
theorem srvKVFacts_fire (V : client.WEnv GF) (γ : KVNames) (hst : γ.st = V.kst) (L : mvcc.Log)
    (Q : KVState → IProp GF) :
    client.srvKVFacts V ∗ □ V.W.histLb L ∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ⊢
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝ := by
  iintro ⟨#Hk, #HL, #Hau⟩
  iunfold client.srvKVFacts at Hk
  icases Hk with ⟨%on, %γr, #Hc, %Hp, -, %Ht⟩
  ihave %HNx := srvKVCoreM_Nx on V.R.E γr $$ Hc
  irevert HL
  rw [Ht.1]
  iintro #HL
  iunfold srvApi.histLb at HL
  icases HL with ⟨-, %L', %HL', #Hx, -⟩
  ihave Hx' : V.R.E.Nx L' $$ []
  · rw [HNx]; iexact Hx
  imod srvKVCoreM_fire γr.kv.au V.R.E γr γ (by rw [hst, Hp.1]) rfl L' Q $$ Hc Hx' Hau with ⟨%C, %lt, -, #HQ, %HC⟩
  imodintro
  iexists C, lt
  iframe HQ
  ipureintro; exact HL'.1.trans HC

/-- **A member's read update fires** (at some witnessed log). -/
theorem srvKVFacts_fire0 (V : client.WEnv GF) (γ : KVNames) (hst : γ.st = V.kst)
    (Q : KVState → IProp GF) :
    client.srvKVFacts V ∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ⊢
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) := by
  iintro ⟨#Hk, #Hau⟩
  ihave #Hk' := Hk
  iunfold client.srvKVFacts at Hk'
  icases Hk' with ⟨%on, %γr, #Hc, %Hp, -, -⟩
  imod srvKVCoreM_someNx on V.R.E γr $$ Hc with ⟨%L, Hx⟩
  imod srvKVCoreM_fire γr.kv.au V.R.E γr γ (by rw [hst, Hp.1]) rfl L Q $$ Hc Hx Hau with ⟨%C, %lt, -, #HQ, -⟩
  imodintro
  iexists C, lt
  iexact HQ

/-- **A response at the server's level is a read of the state** (see the file header): the caller's
read update fires (`srvKVFacts_fire`, in the member's auth mode) at the watched log the response's
facts are of (at some witnessed log if none), at a state `σ` whose events are that log's, so the
response's are `σ`'s; `σ` is well formed through the position the response moves to (the watched
log's state's prefix, `kvLogOkTo_of_prefix`, its model facts `srvWLaws`'). Strict M1: at the
member's watch facts `V.W` (the server's `histLb`, `srvKVFacts`' tie), in place of mvcc's sealed
`evLog` and the start log's seal. -/
theorem raw_to_state (V : client.WEnv GF) (γ : KVNames) (hst : γ.st = V.kv.st) (o : OpFull)
    (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel)
    (Q : KVState → IProp GF) (σ0 : KVState) :
    ⊢ client.epKV V -∗ client.srvWLaws V.W -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗ □ Q σ0 -∗
      posQ o Q c -∗ client.rawRespOk V.W o c c' v r ={⊤}=∗
      ∃ σ : KVState, □ Q σ ∗ watchStateRespOkP o σ c c' v r := by
  have hn : ∀ x : w64, sint.nat x = (sint.Z x).toNat := fun _ => rfl
  iintro #Hk #Hl #Hau #HQ0 #Hpos #Hraw
  iunfold client.epKV at Hk
  -- a response that reports no state: the watch's first firing (#92 watchdist S3: `wsAu`'s)
  unfold client.rawRespOk
  icases Hraw with (⟨%Herr, #Hse⟩ | %Hne | ⟨%Hp, %L, #HL, %HLp⟩ |
    ⟨%Hev, %L, %kvs, #HL, %HLe, #Hkv, #Hpk⟩)
  · imodintro; iexists σ0; iframe HQ0
    unfold watchStateRespOkP
    isplitr
    · unfold watchStateRespOk; ileft; iframe Hse; ipureintro; exact Herr
    iapply respPkOk_nil; rw [Herr.2.1]; exact rangeEvents_same _ _ _
  · imodintro; iexists σ0; iframe HQ0
    unfold watchStateRespOkP
    isplitr
    · unfold watchStateRespOk; iright; ileft; ipureintro; exact Hne
    iapply respPkOk_nil; rw [Hne.2.2.2]; exact rangeEvents_same _ _ _
  · imod (client.wLawsAt_fire V.kv γ hst V.W L Q) $$ Hk HL Hau with ⟨%C, %ltC, #HQ, %HLC⟩
    ihave %Hlk := client.srvWLaws_model V.W L $$ [$Hl $HL]
    imodintro; iexists kvStateOf C ltC; iframe HQ
    obtain ⟨hv, hpn, hc0, hcl, hc', -⟩ := Hp
    obtain ⟨hpl, hnone⟩ := HLp
    have hCl := HLC.length_le
    have hnone' : (kvStateOf C ltC).rangeEvents o (sint.nat c + 1) (sint.nat r.hdrRev + 1) = [] := by
      rw [rangeEvents_kvStateOf C (lt := ltC) o _ _ (by omega) (by simp only [hn]; omega),
        ← rangeLogEvents_prefix HLC o (by simp only [hn]; omega)]
      exact hnone
    unfold watchStateRespOkP
    isplitr
    · unfold watchStateRespOk; iright; iright; ileft; ipureintro
      refine ⟨hv, hpn, hc0, hcl, hc', ?_, hnone', ?_⟩
      · rw [kvStateOf_rev]; omega
      · exact kvLogOkTo_of_prefix HLC Hlk.1 Hlk.2.2.1 Hlk.2.1 (by simp only [hn]; omega) Hlk.2.2.2
    iapply respPkOk_nil; rw [hc']; exact hnone'
  · imod (client.wLawsAt_fire V.kv γ hst V.W L Q) $$ Hk HL Hau with ⟨%C, %ltC, #HQ, %HLC⟩
    obtain ⟨hv, hne, hc0, hcc, hlast⟩ := Hev
    obtain ⟨hcl, hkl, hre⟩ := HLe
    have hCl := HLC.length_le
    have hevs : (kvStateOf C ltC).rangeEvents o (sint.nat c + 1) (sint.nat c' + 1) =
        rangeLogEvents L o (sint.nat c + 1) (sint.nat c' + 1) := by
      rw [rangeEvents_kvStateOf C (lt := ltC) o _ _ (by omega) (by simp only [hn]; omega),
        ← rangeLogEvents_prefix HLC o (by simp only [hn]; omega)]
    ihave %Hlk := client.srvWLaws_model V.W L $$ [$Hl $HL]
    imodintro; iexists kvStateOf C ltC; iframe HQ
    unfold watchStateRespOkP
    isplitr
    · unfold watchStateRespOk; iright; iright; iright
      isplitr
      · ipureintro
        refine ⟨hv, hne, hc0, hcc, ?_, hlast,
          kvLogOkTo_of_prefix HLC Hlk.1 Hlk.2.2.1 Hlk.2.1 (by simp only [hn]; omega) Hlk.2.2.2⟩
        rw [kvStateOf_rev]; omega
      rw [hevs]
      iapply eventsIs_of_erase _ _ kvs hkl hre $$ Hkv
    unfold respPkOk
    iintro !> %i %e %ev %he %hev
    rw [hevs] at hev
    obtain ⟨j, -, -, hjL, hjm, -, -⟩ :=
      client.rangeLogEvents_mem L o _ _ ev (List.mem_of_getElem? hev)
    have hjz : sint.nat ev.kv.modRev = j := by
      show (sint.Z ev.kv.modRev).toNat = j; rw [hjm]
      have : sint.Z (W64 (j : Int)) = j := by word
      rw [this]; simp
    ihave #Hp := Hpk $$ %i %ev %e %hev %he
    iapply prevKvLogOk_state o L C HLC ev e.prevKv (by omega) $$ Hp

/-! ## An in-process member's facts, as the client's (#92 watchdist, 2026-12-10; design §3, §6) -/

/-- **A member's watch facts meet the laws at the cluster's KV** (`wLawsAt`): the fire law (`srvKVFacts_fire`), the
compaction law (`srvKVFacts_cmp`), the laws of `srvWLaws`, and certified logs lower bounds of the member's notified
log (`srvApi.histLb`'s first conjunct, `W.nlog` the store's `γs.nlog`). The client side of
`ServeOffWatch.srvWOf_entryLaws`. -/
theorem wLawsAt_of_member (V : client.WEnv GF) (hn : V.W.nlog = V.R.E.γs.nlog) :
    client.srvKVFacts V ∗ client.srvWLaws V.W ⊢ client.wLawsAt V.kv V.W := by
  iintro ⟨#Hk, #Hl⟩
  ihave #Hk' := Hk
  iunfold client.srvKVFacts at Hk'
  icases Hk' with ⟨%on, %γr, -, -, -, %Ht⟩
  iunfold client.srvWLaws at Hl
  icases Hl with ⟨#Hp, -, #Hpre, #Hm, -⟩
  iunfold client.wLawsAt
  isplitr
  · iintro !> %L %Q #HL #Hau
    iapply srvKVFacts_fire V V.kv rfl L Q
    iframe Hk HL Hau
  isplitr
  · iintro !> %c Hc
    iapply client.srvKVFacts_cmp V c
    iframe Hk Hc
  iframe Hp Hpre
  isplitr
  · iintro !> %L HL0
    ihave #HL := Hp $$ %L HL0
    ihave %h1 := Hm $$ %L HL
    irevert HL
    rw [Ht.1]
    iintro #HL
    ihave %h2 := srvApi.histLb_noDup γr on V.R.E.γs L $$ HL
    ipureintro
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩
  iintro !> %L HL
  irevert HL
  rw [Ht.1, hn]
  iintro HL
  iunfold srvApi.histLb at HL
  icases HL with ⟨Hlb, -⟩
  iexact Hlb

/-- **A member's KV core gives the firing capability** (`srvKVFacts_fire0`). -/
theorem fireCap_of_member (V : client.WEnv GF) : client.srvKVFacts V ⊢ client.fireCap V := by
  iintro #Hk
  iunfold client.fireCap
  iintro !> %γ %Q %hst #Hau
  imod srvKVFacts_fire0 V γ hst Q $$ [Hk Hau] with ⟨%C, %lt, #HQ⟩
  · iframe #
  imodintro
  iexists kvStateOf C lt
  iexact HQ

/-- A registration at every address of a list holds of a weaker specification at each (`isGrpcStreamMd_mono`). -/
theorem isGrpcStreamsMd_spec_mono (name : GoString) (Up : GoString → Nat → v3rpc.WatchReqM → IProp GF)
    (Spec Spec' : GoString → GrpcMd → StreamSpec (GF := GF) v3rpc.pbWatchResponseU) (Pa : GoString → Prop) :
    ∀ l : List GoString, (∀ a ∈ l, Pa a) →
    (□ ∀ a : GoString, ⌜Pa a⌝ -∗ ∀ md γ Dn, Spec a md γ Dn -∗ Spec' a md γ Dn) ∗
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) l name Up Spec ⊢
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) l name Up Spec'
  | [], _ => by
    iintro -
    simp only [isGrpcStreamsMd]
    itrivial
  | [a], h => by
    iintro ⟨#Hw, #H⟩
    simp only [isGrpcStreamsMd] at *
    iapply (isGrpcStreamMd_mono (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) a _
      (Up a) (Up a) (Spec a) (Spec' a))
    isplitr
    · iintro !> %i %m HU; imodintro; iexact HU
    isplitr
    · iintro !> %md %γ %Dn HS; iapply Hw $$ %a %(h a (by simp)) %md %γ %Dn HS
    iexact H
  | a :: b :: rest, h => by
    iintro ⟨#Hw, #H⟩
    simp only [isGrpcStreamsMd] at *
    icases H with ⟨#H1, #H2⟩
    isplitl []
    · iapply (isGrpcStreamMd_mono (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) a _
        (Up a) (Up a) (Spec a) (Spec' a))
      isplitr
      · iintro !> %i %m HU; imodintro; iexact HU
      isplitr
      · iintro !> %md %γ %Dn HS; iapply Hw $$ %a %(h a (by simp)) %md %γ %Dn HS
      iexact H1
    iapply (isGrpcStreamsMd_spec_mono name Up Spec Spec' Pa (b :: rest)
      (fun x hx => h x (List.mem_cons_of_mem a hx)))
    iframe Hw H2

/-- **The one-way facts from an in-process client's** (design §6): each member's registration `∗-∗` read one way,
its content meeting `wLawsAt` (`wLawsAt_of_member`, with each member's `nlog` its store's); the firing capability
member `0`'s (beside them, `watchConnFactsF`); the row's source vacuous (`V.tbl = false`). -/
theorem watchConnFacts_ofM (V : client.WEnv GF) (htbl : V.tbl = false) :
    client.watchConnFactsM V ⊢ client.watchConnFactsF V := by
  iintro #H
  iunfold client.watchConnFactsM at H
  icases H with ⟨#Hc, #Hgs, #Hd, #Hm, #H5, #H6, #H7, #H8, %Hp⟩
  obtain ⟨hpfx, -, i0, hi0, -⟩ := Hp
  have hnm : 0 < V.nm := by omega
  ihave #Hm0 := Hm $$ %0 %hnm
  iunfold client.watchMemberFactsM at Hm0
  icases Hm0 with ⟨-, -, #Hk0, -⟩
  ihave #Hf := fireCap_of_member (V.atIdx 0) $$ Hk0
  rw [show client.fireCap (V.atIdx 0) = client.fireCap V from rfl] at *
  iunfold client.watchConnFactsF
  iframe Hf
  iunfold client.watchConnFacts
  iframe Hc Hd H5 H6 H7 H8
  isplitl
  · -- the registration, one way, at one content
    ihave #Hgs' := client.isGrpcStreamsMd_watchUpW V htbl _ V.addrs (fun _ h => h) $$ Hgs
    iapply (isGrpcStreamsMd_spec_mono _ _ _ _ (fun a => a ∈ V.addrs) V.addrs (fun _ h => h))
    iframe Hgs'
    iintro !> %a %ha %md %γs %Dn #Hsp
    iunfold v3rpc.watchSpec at Hsp
    iunfold v3rpc.watchStreamSpec at Hsp
    iintro !> %j %m HD
    ihave Hwd := Hsp $$ %j %m
    icases Hwd with ⟨Hto, -⟩
    ihave HDn := Hto $$ HD
    have hia := V.idxOf_lt a ha
    ihave #Hmi := Hm $$ %(V.idxOf a) %hia
    iunfold client.watchMemberFactsM at Hmi
    icases Hmi with ⟨#Hli, -, #Hki, %Hni⟩
    ihave #Hw := wLawsAt_of_member (V.atIdx (V.idxOf a)) Hni $$ [$Hki $Hli]
    rw [show (V.atIdx (V.idxOf a)).kv = V.kv from rfl, show (V.atIdx (V.idxOf a)).W = V.memWOf a from rfl] at *
    iunfold client.watchDnW
    iexists V.memOf a, V.memWOf a
    iframe Hw
    isplitr
    · ipureintro; intro _; rfl
    isplitr
    · iintro !> %ht; rw [htbl] at ht; cases ht
    rw [show V.bindOf (V.memOf a) (auth.mdTokenOf md) =
        client.bindTls (V.memOf a).tag (srvTLSId (V.memOf a).s) (auth.mdTokenOf md) from by
      unfold client.WEnv.bindOf; rw [htbl]; rfl]
    iapply (client.watchDnT_bindTls srvTLSId γs (V.memOf a) (V.memWOf a) (auth.mdTokenOf md)
      (client.bindTls (V.memOf a).tag (srvTLSId (V.memOf a).s) (auth.mdTokenOf md)) j m)
    isplitr
    · iintro !> %info H; iexact H
    rw [← v3rpc.watchDn_eq]
    iexact HDn
  isplitl
  · iunfold client.watchEpLaws
    iunfold client.rowSrc
    iintro !> %ht
    rw [htbl] at ht; cases ht
  ipureintro; exact ⟨hpfx, hnm⟩

end convert

end EtcdGrove
end Perennial
