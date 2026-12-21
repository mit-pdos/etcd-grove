/- Lean-first (no Rocq counterpart).

# The watch workload's responses, with previous key-values and filters (#101 item 11, I-W)

`RunWatch`'s two watches of `wk/` read at the clients' adapter (`client.kmSeenQ`), their responses
`stateOkP` (`WatchPrevDefs.lean`):

* `wkLog_of_seen`: a state the read update fired at has, through a revision it is well formed to, a log
  the client saw that is a watchkv log of the plan (`client.kmLog_take`, `client.kmLog_W`);
* `resp_prev`: a response of the first watch (`WithPrevKV`, `WithFilterDelete`, any fragment option) is
  one of the same watch without the filter of deletes (the log has none: `rangeEvents_noDel`), so etcd's
  (`client.watchRespOk_of_km`) and the plan's (`etcd_partition.resp_km`), and each event's `PrevKv`
  pointer `prevF` (from `respPkOk`: the key's record at the revision before, in the log the client saw);
* `noEvent_put`: a response of the second watch (`WithFilterPut`) has no event (the log has no delete:
  `rangeEvents_noDel_put`; an error has none, `watchStateRespOk`'s first case);
* `wp_collectPrev_plan`: `collectPrev` over a plan of puts (`etcdstart.wp_Collect_plan`'s copy), each
  event's plan fact and its pointer's fact `G`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchPrevDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.collectPrev

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3
  go_etcd_io.etcd.server.v3.etcdserver mvcc
open etcd_dist etcdstart

section pure
variable [GooseExts]

/-- **`RunWatch`'s first watch's options** (I-W): a prefix watch of `wk/` from revision `1` with
progress and created notifications, previous key-values, deletes filtered out, fragments accepted. -/
def wkPrevOpts : List (OpFull → OpFull) :=
  [withPrefixM, withRevM (W64 1), withProgressNotifyM, withCreatedNotifyM, withPrevKVM,
    withFilterDeleteM, withFragmentM]

/-- **`RunWatch`'s second watch's options** (I-W): a prefix watch of `wk/` from revision `1`, puts
filtered out. -/
def wkPutOpts : List (OpFull → OpFull) := [withPrefixM, withRevM (W64 1), withFilterPutM]

/-- The first watch's model: `resp_prev`'s premises, and the watch's that do not depend on fragments. -/
theorem wk_prev_opts :
    (opWatchModel etcd_partition.wkPfx wkPrevOpts).key = etcd_partition.wkPfx ∧
    (opWatchModel etcd_partition.wkPfx wkPrevOpts).base.rangeEnd =
      prefixRangeEnd etcd_partition.wkPfx ∧
    (opWatchModel etcd_partition.wkPfx wkPrevOpts).base.rev = W64 1 ∧
    (opWatchModel etcd_partition.wkPfx wkPrevOpts).base.filterPut = false ∧
    (opWatchModel etcd_partition.wkPfx wkPrevOpts).base.prevKV = true ∧
    ¬ opWatchPanics etcd_partition.wkPfx wkPrevOpts ∧
    watchSizeOk (opWatchModel etcd_partition.wkPfx wkPrevOpts) ∧
    (opWatchModel etcd_partition.wkPfx wkPrevOpts).key ≠ [] := by
  simp [wkPrevOpts, opWatchModel, opWatchPanics, OpFull.watchPanics, op_simps, watchSizeOk]
  all_goals decide

/-- The first watch's model is a range watch (I-W): fragments are accepted (`WithFragment`), which
`isRangeWatchP` allows. -/
theorem wk_prev_frag :
    (opWatchModel etcd_partition.wkPfx wkPrevOpts).isRangeWatchP (W64 1) = true := by
  simp [wkPrevOpts, opWatchModel, op_simps, OpFull.isRangeWatchP]
  all_goals decide

/-- The second watch's model: `noEvent_put`'s premise and the watch's. -/
theorem wk_put_opts :
    (opWatchModel etcd_partition.wkPfx wkPutOpts).base.filterPut = true ∧
    (opWatchModel etcd_partition.wkPfx wkPutOpts).isRangeWatchP (W64 1) = true ∧
    ¬ opWatchPanics etcd_partition.wkPfx wkPutOpts ∧
    watchSizeOk (opWatchModel etcd_partition.wkPfx wkPutOpts) ∧
    (opWatchModel etcd_partition.wkPfx wkPutOpts).key ≠ [] := by
  simp [wkPutOpts, opWatchModel, opWatchPanics, OpFull.watchPanics, op_simps, watchSizeOk,
    OpFull.isRangeWatchP]
  all_goals decide

end pure

section resp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A state the client saw has a watchkv log** (I-W) through a revision `x` it is well formed to:
its log through `x`, which the client saw (`kmLog`), is one of the plan `P`. -/
theorem wkLog_of_seen (γ : KMNames) (P : List (GoString × GoString))
    (hW : γ.W = etcd_partition.wkW P) (l0 : List (List Change)) (σ : KVState) (x : Nat)
    (hok : kvLogOkTo σ x) :
    ⊢ kmInv (GF := GF) γ -∗ kmSeenQ γ l0 σ ={⊤}=∗
      kmLog γ (σ.log.take (x + 1)) ∗ ⌜etcd_partition.WkLog P (σ.log.take (x + 1))⌝ := by
  iintro #Hinv #HQ
  iunfold kmSeenQ at HQ
  icases HQ with ⟨#Hlb, -⟩
  ihave #HL := kmLog_take γ σ x hok $$ Hlb
  ihave Hm := kmLog_W γ (σ.log.take (x + 1)) $$ Hinv HL
  imod Hm with %Hw
  obtain ⟨cs, hcs, hpre⟩ := Hw
  rw [hW] at hcs
  imodintro
  iframe HL
  ipureintro
  exact hcs.1.prefix hpre

/-- The events of a state with a watchkv log through `x` keep every revision's events up to `x`
through a filter of deletes (I-W). -/
theorem noDel_of_wk {P : List (GoString × GoString)} (σ : KVState) (x : Nat) (hok : kvLogOkTo σ x)
    (hw : etcd_partition.WkLog P (σ.log.take (x + 1))) (lo hi : Nat) (hhi : hi ≤ x + 1) :
    ∀ m, lo ≤ m → m < hi → ∀ ev ∈ σ.revEvents m, ev.del = false :=
  fun m _ hm => wk_revEvents_put σ x hok hw m (by omega)

/-- **A response of the watch filtering puts out has no event** (I-W): an error or a response
without events has none, a progress notification none, and a response with events would be the
state's range events kept by the filter, none (no delete in a watchkv log). -/
theorem noEvent_put (γ : KMNames) (P : List (GoString × GoString))
    (hW : γ.W = etcd_partition.wkW P) (l0 : List (List Change)) (o : OpFull)
    (hfp : o.base.filterPut = true) (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse)
    (r : RespModel) :
    ⊢ □ kmInv (GF := GF) γ -∗ stateOkP o (kmSeenQ γ l0) c c' v r ={⊤}=∗ ⌜r.events = []⌝ := by
  iintro #Hinv Hs
  iunfold stateOkP at Hs
  icases Hs with ⟨%σ, #HQg, #Hok, -, -⟩
  iunfold watchStateRespOk at Hok
  icases Hok with (⟨%H, -⟩ | %H | %H | ⟨%H, #Hev⟩)
  · imodintro; ipureintro; exact H.2.2
  · imodintro; ipureintro; exact H.2.1
  · imodintro; ipureintro; exact isProgressNotify_events H.2.1
  obtain ⟨hne, hev, hc0, hcc, hrv, hlast, hok⟩ := H
  ihave #HQ : □ kmSeenQ γ l0 σ $$ []
  · iapply HQg; ipureintro; exact ⟨hne, Or.inl hev⟩
  imod (wkLog_of_seen γ P hW l0 σ (sint.nat c') hok) $$ Hinv HQ with ⟨-, %hw⟩
  have h0 := rangeEvents_noDel_put σ o (sint.nat c + 1) (sint.nat c' + 1) hfp
    (noDel_of_wk σ (sint.nat c') hok hw _ _ (Nat.le_refl _))
  iunfold eventsIs at Hev
  icases Hev with ⟨%hlen, -⟩
  rw [h0] at hlen
  exact absurd (List.length_eq_zero_iff.1 hlen) hev

/-- **A response of the watch with previous key-values, at the adapter** (I-W): its watch is a prefix
watch of `wk/` from revision `1` that does not filter puts out and asks for previous key-values (it may
filter deletes out: the log has none). As the plan's (`etcd_partition.resp_km`): the position moves past
its events, each a put of the plan at its revision; and each event's `PrevKv` pointer is `prevF`. -/
theorem resp_prev (γ : KMNames) (P : List (GoString × GoString))
    (hW : γ.W = etcd_partition.wkW P) (hpk : ∀ kv ∈ P, etcd_partition.wkPfx <+: kv.1)
    (l0 : List (List Change)) (o : OpFull) (hk : o.key = etcd_partition.wkPfx)
    (he : o.base.rangeEnd = prefixRangeEnd etcd_partition.wkPfx) (hrev : o.base.rev = W64 1)
    (hfp : o.base.filterPut = false) (hpv : o.base.prevKV = true)
    (n : Nat) (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel)
    (hne : ¬ watchErr v) (hcur : Cur n c) :
    ⊢ kmInv (GF := GF) γ -∗ etcdReached (EM := etcdModelOfKV γ) (W64 0) -∗
      stateOkP o (kmSeenQ γ l0) c c' v r ={⊤}=∗
      ⌜Cur (n + r.events.length) c'⌝ ∗ eventsPkAt v.Events' r.events ∗
      □ ∀ (j : Nat) (e : EvModel), ⌜r.events[j]? = some e⌝ -∗
        evFactR (etcd_partition.revAtK γ) P (2 + n + j) e ∗ prevF γ P e.key e.rev e.prevKv := by
  iintro #Hinv #Hr0 Hs
  iunfold stateOkP at Hs
  icases Hs with ⟨%σ, #HQg, #Hok, #Hpk, #Hev⟩
  have hp : etcd_partition.wkPfx ≠ [] := by decide
  have h10 : (W64 1 - W64 1 : w64) = W64 0 := by decide
  ihave #Hr0' : etcdReached (EM := etcdModelOfKV γ) (W64 1 - W64 1) $$ []
  · rw [h10]; iexact Hr0
  -- the same watch without the filter of deletes
  let o' : OpFull := { o with base := { o.base with filterDelete := false } }
  have hk' : o'.key = etcd_partition.wkPfx := hk
  have he' : o'.base.rangeEnd = prefixRangeEnd etcd_partition.wkPfx := he
  have hrev' : o'.base.rev = W64 1 := hrev
  have hnf : o'.base.filterPut = false ∧ o'.base.filterDelete = false := ⟨hfp, rfl⟩
  iunfold watchStateRespOk at Hok
  icases Hok with (⟨%H, -⟩ | %H | %H | ⟨%H, #Hevs⟩)
  · exact absurd H.1 hne
  · -- no event, no progress
    ihave #Hok' : watchStateRespOk o' σ c c' v r $$ []
    · iunfold watchStateRespOk; iright; ileft; ipureintro; exact H
    ihave Hw := watchRespOk_of_km γ l0 etcd_partition.wkPfx hp o' (W64 1) hk' he' hrev' hnf σ c c' v r
      $$ [HQg Hr0' Hok']
    · isplitr
      · iexact HQg
      isplitr
      · iexact Hr0'
      iexact Hok'
    imod (etcd_partition.resp_km γ P hW hpk n c c' v r hne hcur) $$ Hinv Hw with ⟨%Hcur', -⟩
    imodintro
    iframe Hev
    isplitr
    · ipureintro; exact Hcur'
    iintro !> %j %e %hj
    rw [H.2.1] at hj; simp at hj
  · -- a progress notification
    obtain ⟨hne', hpn, hc0, hch, hc', hle, hnil, hok⟩ := H
    ihave #HQ : □ kmSeenQ γ l0 σ $$ []
    · iapply HQg; ipureintro; exact ⟨hne', Or.inr hpn⟩
    imod (wkLog_of_seen γ P hW l0 σ (sint.nat r.hdrRev) hok) $$ Hinv HQ with ⟨-, %hw⟩
    have hEq := rangeEvents_noDel σ o o' (sint.nat c + 1) (sint.nat r.hdrRev + 1) rfl rfl rfl
      (noDel_of_wk σ (sint.nat r.hdrRev) hok hw _ _ (Nat.le_refl _))
    ihave #Hok' : watchStateRespOk o' σ c c' v r $$ []
    · iunfold watchStateRespOk; iright; iright; ileft; ipureintro
      exact ⟨hne', hpn, hc0, hch, hc', hle, by rw [← hEq]; exact hnil, hok⟩
    ihave Hw := watchRespOk_of_km γ l0 etcd_partition.wkPfx hp o' (W64 1) hk' he' hrev' hnf σ c c' v r
      $$ [HQg Hr0' Hok']
    · isplitr
      · iexact HQg
      isplitr
      · iexact Hr0'
      iexact Hok'
    imod (etcd_partition.resp_km γ P hW hpk n c c' v r hne hcur) $$ Hinv Hw with ⟨%Hcur', -⟩
    imodintro
    iframe Hev
    isplitr
    · ipureintro; exact Hcur'
    iintro !> %j %e %hj
    rw [isProgressNotify_events hpn] at hj; simp at hj
  -- events
  obtain ⟨hne', hev, hc0, hcc, hrv, hlast, hok⟩ := H
  ihave #HQ : □ kmSeenQ γ l0 σ $$ []
  · iapply HQg; ipureintro; exact ⟨hne', Or.inl hev⟩
  imod (wkLog_of_seen γ P hW l0 σ (sint.nat c') hok) $$ Hinv HQ with ⟨#HL, %hw⟩
  have hEq := rangeEvents_noDel σ o o' (sint.nat c + 1) (sint.nat c' + 1) rfl rfl rfl
    (noDel_of_wk σ (sint.nat c') hok hw _ _ (Nat.le_refl _))
  ihave #Hok' : watchStateRespOk o' σ c c' v r $$ []
  · iunfold watchStateRespOk; iright; iright; iright
    isplitr
    · ipureintro; exact ⟨hne', hev, hc0, hcc, hrv, hlast, hok⟩
    rw [← hEq]; iexact Hevs
  ihave Hw := watchRespOk_of_km γ l0 etcd_partition.wkPfx hp o' (W64 1) hk' he' hrev' hnf σ c c' v r
    $$ [HQg Hr0' Hok']
  · isplitr
    · iexact HQg
    isplitr
    · iexact Hr0'
    iexact Hok'
  imod (etcd_partition.resp_km γ P hW hpk n c c' v r hne hcur) $$ Hinv Hw with ⟨%Hcur', #Hfs⟩
  imodintro
  iframe Hev
  isplitr
  · ipureintro; exact Hcur'
  iintro !> %j %e %hj
  ihave #Hf := Hfs $$ %j %e %hj
  isplitr
  · iexact Hf
  -- the pointer
  icases evFactR_elim $$ Hf with ⟨%Hfe, -⟩
  iunfold eventsIs at Hevs
  icases Hevs with ⟨%hlen, #Hall⟩
  have hjl : j < r.events.length := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨ev, hevj⟩ : ∃ ev, (σ.rangeEvents o (sint.nat c + 1) (sint.nat c' + 1))[j]? = some ev :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  ihave #Hei := Hall $$ %j %e %ev %hj %hevj
  iunfold eventIs at Hei
  icases Hei with ⟨%hei, -⟩
  iunfold respPkOk at Hpk
  ihave #Hpo := Hpk $$ %j %e %ev %hj %hevj
  irevert Hpo
  unfold prevKvOk
  rw [if_pos hpv]
  iintro #Hpo
  iunfold prevF
  icases Hpo with (%hnull | ⟨%rc, %hrc, #Hkv⟩)
  · ileft; ipureintro; exact hnull
  iright
  iexists σ.log.take (sint.nat c' + 1), rc
  iframe HL
  -- the event's revision is at most the position's (`Cur`), so below the log's length
  obtain ⟨hl, -⟩ := kvLogOkTo_len hok
  have hrx := hok.2.1
  have hlen1 : 1 ≤ r.events.length := by omega
  have hc'z : sint.Z c' = 1 + (n + r.events.length) := by
    rcases Hcur' with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  have hez : sint.Z e.rev = 2 + n + j := by rw [Hfe.2]; push_cast; omega
  have hm : sint.nat e.rev - 1 < sint.nat c' + 1 := by
    show (sint.Z e.rev).toNat - 1 < (sint.Z c').toNat + 1
    omega
  have hLl : (σ.log.take (sint.nat c' + 1)).length = sint.nat c' + 1 := by
    rw [List.length_take]; omega
  isplitr
  · ipureintro
    refine ⟨hw, by omega, ?_⟩
    rw [stateAt_take' σ.log (sint.nat c' + 1) _ hm]
    have h1 := kvStateOf_at σ.log (lt := σ.leases) (sint.nat e.rev - 1) (by omega)
    rw [← hok.1] at h1
    have h2 := hrc.2
    rw [← hei.2.2, ← hei.2.1, h1] at h2
    exact h2
  rw [hei.2.1]
  iexact Hkv

/-- **`collectPrev(wch, upTo)` over a plan of puts** (I-W; `etcdstart.wp_Collect_plan`'s copy): each
response's events are puts of the plan `P` at consecutive revisions from `2` (`evFactR`), with a fact
`G` of each event's key, revision and `PrevKv` pointer; on `true`, `collectOk` of the events and, for
each, its plan fact and `G`. -/
theorem wp_collectPrev_plan
    [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    (wp_collectPrev : collectPrev.spec (GF := GF) (hG := hG))
    (Ok : RespOk GF) (R : Nat → GoString → GoString → IProp GF) (A : IProp GF)
    (P : List (GoString × GoString)) (G : GoString → w64 → Loc → IProp GF)
    (wch : Loc) (γ : EtcdWatchNames) (upTo : w64)
    (hP : ∀ (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel),
      Persistent (Ok c c' v r))
    (hG' : ∀ k rv p, Persistent (G k rv p))
    (Hce : ∀ (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel),
      Ok c c' v r ⊢ go_etcd_io.etcd.cache.v3.statusErrOk v.closeErr')
    (Hresp : ∀ (n : Nat) (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse)
      (r : RespModel), ¬ watchErr v → Cur n c →
      ⊢ □ A -∗ Ok c c' v r ={⊤}=∗
        ⌜Cur (n + r.events.length) c'⌝ ∗ eventsPkAt v.Events' r.events ∗
        □ ∀ (j : Nat) (e : EvModel), ⌜r.events[j]? = some e⌝ -∗
          evFactR R P (2 + n + j) e ∗ G e.key e.rev e.prevKv) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        isRespChan wch γ Ok ∗ etcdWatchConsumer γ 0 (W64 0) ∗ □ A }}
      (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.collectPrev))
        (Val #wch)) (Val #upTo))
    {{ (sl psl : GoSlice) (ok : Bool), RET (PairV (PairV #sl #psl) #ok);
        ⌜ok = true⌝ -∗ ∃ (evs : List wev) (ps : List Loc), sl ↦* evs ∗ psl ↦* ps ∗
          ⌜ps.length = evs.length⌝ ∗ collectOk R P upTo evs ∗
          □ ∀ (i : Nat) (e : wev) (p : Loc), ⌜evs[i]? = some e⌝ -∗ ⌜ps[i]? = some p⌝ -∗
            planEvF R P i e ∗ G e.Key' e.Rev' p }} := by
  iintro %Φ Hpre HΦ
  have Hresp' : ∀ (n : Nat) (c c' : w64) (v : go_etcd_io.etcd.client.v3.WatchResponse)
      (r : RespModel), ¬ watchErr v → Cur n c →
      ⊢ □ A -∗ Ok c c' v r ={⊤}=∗
        ⌜Cur (n + r.events.length) c'⌝ ∗ eventsPkAt v.Events' r.events ∗
        □ ∀ (j : Nat) (e : EvModel), ⌜r.events[j]? = some e⌝ -∗
          ∃ kvv : EtcdKv, kvValAt e.kv kvv ∗
            iprop(planEvF R P (n + j) (evWev e kvv.value) ∗
              G (evWev e kvv.value).Key' (evWev e kvv.value).Rev' e.prevKv) := by
    intro n c c' v r hnw hc
    iintro #HA Hok
    imod (Hresp n c c' v r hnw hc) $$ HA Hok with ⟨%Hcur, Hpk, #Hev⟩
    imodintro
    iframe Hpk
    isplitr
    · ipureintro; exact Hcur
    iintro !> %j %e %he
    ihave ⟨Hf, #Hg⟩ := Hev $$ %j %e %he
    icases evFactR_elim $$ Hf with ⟨%Hfe, %v', %kvv, #Hkvv, %Hval, Hr⟩
    iexists kvv
    isplitr
    · iexact Hkvv
    isplitl [Hr]
    · iunfold planEvF
      simp only [evWev, Hfe.1, _root_.decide_true]
      isplitr
      · ipureintro
        refine ⟨trivial, ?_, ?_⟩
        · rw [Hfe.2]; omega
        · rw [Hval.1]; exact Hval.2
      rw [show 2 + (n + j) = 2 + n + j by omega, Hval.1]
      iexact Hr
    simp only [evWev]
    iexact Hg
  wp_apply (wp_collectPrev Ok Cur (fun i e p => iprop(planEvF R P i e ∗ G e.Key' e.Rev' p)) A wch γ
      upTo (W64 0) Cur_zero hP Hce Hresp') $$ [$Hpre]
    as %sl %psl %ok Hpost
  iapply HΦ
  iintro %hok
  ispecialize Hpost $$ %hok
  icases Hpost with ⟨%evs, %ps, Hs, Hps, %Hpl, %Hup, #Hall⟩
  iexists evs, ps
  iframe Hs Hps
  isplitr
  · ipureintro; exact Hpl
  isplitr
  · ihave %Hf : ⌜∀ (i : Nat) (e : wev), evs[i]? = some e →
        e.Put' = true ∧ sint.Z e.Rev' = 2 + i ∧ (e.Key', e.Val') ∈ P⌝ $$ []
    · iapply BI.pure_forall.2
      iintro %i
      iapply BI.pure_forall.2
      iintro %e
      by_cases hi : evs[i]? = some e
      · have hil : i < ps.length := by
          rw [Hpl]; exact (List.getElem?_eq_some_iff.1 hi).1
        ihave ⟨H, -⟩ := Hall $$ %i %e %(ps[i]) %hi %(List.getElem?_eq_getElem hil)
        iunfold planEvF at H
        icases H with ⟨%H, -⟩
        ipureintro; intro _; exact H
      · ipureintro; intro h; exact absurd h hi
    iapply collectOk_intro
    · have hlen : ∀ hne : evs ≠ [], evs.length + 1 < 2 ^ 63 ∧
          sint.Z (evs.getLast hne).Rev' = 1 + evs.length := by
        intro hne
        have hl : evs[evs.length - 1]? = some (evs.getLast hne) := by
          rw [List.getLast_eq_getElem]; exact List.getElem?_eq_getElem _
        have h := (Hf _ _ hl).2.1
        have hpos : 0 < evs.length := List.length_pos_iff.mpr hne
        generalize evs.getLast hne = x at h ⊢
        have hx : sint.Z x.Rev' < 2 ^ 63 := by word
        constructor <;> omega
      refine ⟨?_, ?_, Hf⟩
      · rcases Hup with h | ⟨e, he, hle⟩
        · exact Or.inl h
        · right
          have hne : evs ≠ [] := by intro h; rw [h] at he; simp at he
          rw [List.getLast?_eq_some_getLast hne] at he
          cases he
          have := (hlen hne).2
          omega
      · by_cases hne : evs = []
        · rw [hne]; simp
        · exact (hlen hne).1
    iintro !> %i %e %he
    have hil : i < ps.length := by rw [Hpl]; exact (List.getElem?_eq_some_iff.1 he).1
    ihave ⟨H, -⟩ := Hall $$ %i %e %(ps[i]) %he %(List.getElem?_eq_getElem hil)
    iunfold planEvF at H
    icases H with ⟨-, H⟩
    iexact H
  iexact Hall

end resp

section watcher
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A watch of the adapter's KV, read with its `PrevKv` pointers** (I-W; `isEtcdWatcher_of_kmR`'s
copy at `kvWatcherW`'s own channel): a range watch (any event filter, `WithPrevKV` allowed) of a
non-empty key (its model's), from revision `rev ≥ 1`, returns a channel of `stateOkP` responses read at states the
client saw after `l0` (`kmSeenQ`), its consumer at `rev - 1`. -/
theorem watch_km_prev (w : Loc) (γ : KMNames) (l0 : List (List Change)) :
    kvWatcherW (GF := GF) w γ.kv ∗ kmInv γ ∗ monoListLbOwn γ.ch l0 ⊢
    □ ∀ (ctx : GoInterfaceOk) (cs : _root_.Perennial.context.ContextDesc (IProp GF)) (key : GoString)
        (sl : GoSlice) (gs : List (OpFull → OpFull)) (rev : w64),
      {{ _root_.Perennial.context.isContext ctx cs ∗ metadata.outgoingCtxOkC ctx ∗ optsAt sl gs ∗
          ⌜(opWatchModel key gs).isRangeWatchP rev = true ∧ ¬ opWatchPanics key gs ∧
            1 ≤ sint.Z rev ∧ watchSizeOk (opWatchModel key gs) ∧ (opWatchModel key gs).key ≠ []⌝ }}
        (App (App (App (Val #(methods (watcherIfaceOf w).ty go!"Watch" (watcherIfaceOf w).v))
          (Val #(GoInterface.ok ctx))) (Val #key)) (Val #sl))
      {{ (ch : Loc) (γw : EtcdWatchNames), RET #ch;
          isRespChan ch γw (stateOkP (opWatchModel key gs) (kmSeenQ γ l0)) ∗
          etcdWatchConsumer γw 0 (rev - W64 1) }} := by
  iintro ⟨#Hw, #Hinv, #Hl0⟩
  ihave #Hrs := kmReadSrc_of_kmInv γ $$ Hinv
  ihave #Hau := kmReadSrc_au γ l0 $$ [$Hrs $Hl0]
  iintro !> %ctx %cs %key %sl %gs %rev %Φ !> ⟨#Hctx, #HctxO, #Hopts, %Hpre⟩ HΦ
  obtain ⟨hrw, hnp, hrev, hsz, hkey⟩ := Hpre
  ihave #HctxO' := HctxO
  iunfold metadata.outgoingCtxOkC at HctxO'
  icases HctxO' with ⟨%om, #Hom⟩
  iunfold kvWatcherW at Hw
  ihave #HW := Hw $$ %ctx %cs %om %key %sl %gs %rev %(kmSeenQ γ l0)
  iapply HW $$ [] [HΦ]
  · isplitr
    · iapply EtcdGrove.context.watchCtx_of_isContext; isplitl [] <;> iassumption
    iframe #
    isplitr
    · ipureintro; exact ⟨hrw, hnp, hrev, hsz⟩
    iunfold kvReadAu at Hau
    iunfold kvAu at Hau
    iexact Hau
  inext
  rw [OpFull.watchNorm_of_ne _ hkey]
  iintro %ch %γw ⟨#Hs, Hc, Hi⟩
  iapply HΦ
  isplitr
  · iapply isRespChan_of_statePD; iexact Hs
  unfold etcdWatchConsumer
  iexists []
  iframe Hc Hi
  ipureintro; rfl

end watcher

end etcd_dist_client
end EtcdGrove
end Perennial
