/-
**The deployed watcher meets `isCursorWatcher`** at the clients' adapter (`etcdModelOfKV γ`), for every adapter whose
property gives distinct keys per revision (`KMNames.NoDup`). Each response reads the KV's state, and the read update
keeps the property as well as the observed prefix (`kmSeenW`), so an event is a change of the state at its own
revision. Moved out of `experimental/recipes/QueueWatchKM.lean` and generalized (any property, the whole keyspace).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.CursorWatcher
public import Proof.go_etcd_io.etcd.client.v3.WatchContent
public import Proof.go_etcd_io.etcd.client.v3.KMWatchDefs
public import Proof.go_etcd_io.etcd.client.v3.KVWatcher

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.client

open Iris Iris.BI Iris.ProofMode mvcc txn go_etcd_io.etcd.cache.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- **What a watch's read learns**: the changes the client saw, with the application's property. -/
def kmSeenW (γ : KMNames) (σ : KVState) : IProp GF :=
  iprop(monoListLbOwn γ.ch σ.changes ∗ ⌜γ.W σ.changes⌝)

theorem km_readW_au (γ : KMNames) :
    kmInv (GF := GF) γ ⊢ kvReadAu γ.kv (kmSeenW γ) := by
  have Hm := kmN_mask
  iintro #Hinv
  unfold kvReadAu kvAu
  imodintro
  iauintro
  unfold atomic_acc
  iunfold kmInv at Hinv
  icases Hinv with ⟨%γs, #Hh, #Hinv⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%σ, %m, Hσ, Hc, Ht, %Hm⟩
  ihave #Hlb := monoListLbOwn_get γ.ch 1 σ.changes $$ Hc
  imod (kvHalfAt_accH γ.kv γs σ ((((⊤ : CoPset) \ ↑srvRaftN) \ ↑kvN) \ ↑kmN)
    (kvHalfN_mask_ne "client_kv_model" (by decide))) $$ [$Hh $Hσ] with ⟨Hσ, Hback⟩
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose2
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    imod Hclose2 with -
    icases Hback with ⟨Hback, -⟩
    imod Hback $$ Hσ with Hσ
    imod Hclose $$ [Hσ Hc Ht] with -
    · inext; iexists σ, m; iframe; ipureintro; exact Hm
    imodintro
    iempintro
  · iintro ⟨Hσ, -⟩
    imod Hclose2 with -
    icases Hback with ⟨Hback, -⟩
    imod Hback $$ Hσ with Hσ
    imod Hclose $$ [Hσ Hc Ht] with -
    · inext; iexists σ, m; iframe; ipureintro; exact Hm
    imodintro
    imodintro
    unfold kmSeenW
    iframe Hlb
    ipureintro; exact Hm.2

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] in
theorem kvLogOkTo_rangeEvents (σ : KVState) (o : OpFull) (c c' : w64)
    (hok : kvLogOkTo σ (sint.nat c')) :
    σ.rangeEvents o (sint.nat c + 1) (sint.nat c' + 1) =
      rangeLogEvents (σ.log.take (sint.nat c' + 1)) o (sint.nat c + 1) (sint.nat c' + 1) := by
  obtain ⟨hl, -⟩ := kvLogOkTo_len hok
  have hr := hok.2.1
  have h := rangeEvents_kvStateOf σ.log (lt := σ.leases) o (sint.nat c + 1) (sint.nat c' + 1)
    (by omega) (by omega)
  rw [← hok.1] at h
  rw [h, rangeLogEvents_prefix (List.take_prefix (sint.nat c' + 1) σ.log) o
    (by rw [List.length_take]; omega)]

/-- **The adapter's property gives distinct keys per revision** in every log the client saw. The log's own
well-formedness may be used (the recipes' does). A put and a delete of one key at one revision would make an
event disagree with the state at its revision. -/
def KMNames.NoDup (γ : KMNames) : Prop :=
  ∀ (l : List (List Change)) (L : Log), γ.W l → L <+: [] :: l → LogWf' L → NoDupKeysPerRev L

/-- An observed event belongs to the prefix selected by the watch and is
strictly after the consumer's cursor. The state is at the event's own revision. -/
theorem km_range_event (γ : KMNames) (hnd : γ.NoDup) (pfx : GoString) (o : OpFull) (rev : w64)
    (hu : KeyRangeUnder pfx o.key o.base.rangeEnd)
    (c c' : w64) (hev : sint.Z rev ≤ sint.Z c + 1)
    (σ : KVState) (hok : kvLogOkTo σ (sint.nat c')) (e : EvModel) (ev : EvM)
    (he : ev ∈ σ.rangeEvents o (sint.nat c + 1) (sint.nat c' + 1)) :
    □ kmSeenW (GF := GF) γ σ ∗ eventIs e ev ⊢
      rangeWatchEvOk (EM := etcdModelOfKV γ) pfx o rev e := by
  iintro ⟨#Hseen, #He⟩
  iunfold kmSeenW at Hseen
  icases Hseen with ⟨#Hlb, %Hlog⟩
  iunfold eventIs at He
  icases He with ⟨%Hinfo, #Hkv⟩
  obtain ⟨ht, hk, hr⟩ := Hinfo
  rw [kvLogOkTo_rangeEvents σ o c c' hok] at he
  obtain ⟨hmem, hin⟩ := List.mem_filter.1 he
  have hkey := (Bool.and_eq_true_iff.mp hin).1
  obtain ⟨j, hj, hj', hevj⟩ := (mem_logEvents _ _ _ ev).1 hmem
  have h63 := hok.2.2.1
  have hwf := hok.2.2.2.1
  obtain ⟨hlen, -⟩ := kvLogOkTo_len hok
  have hrv := hok.2.1
  let L := σ.log.take (sint.nat c' + 1)
  have hL : L.length = sint.nat c' + 1 := by unfold L; rw [List.length_take]; omega
  have hnod : NoDupKeysPerRev L := hnd _ L Hlog (List.take_prefix _ _) hwf
  obtain ⟨hmod, -, hput, hdel⟩ := evsOfRevM_state L hwf (by omega) hnod
    j (by omega) (by omega) ev hevj
  have hjz : sint.Z (W64 (j : Int)) = j := by word
  have hjc : sint.Z c ≤ (sint.nat c : Int) := by
    change sint.Z c ≤ ((sint.Z c).toNat : Int)
    omega
  have hjr : e.rev = W64 (j : Int) := hr.trans hmod
  ihave #HL := kmLog_take γ σ (sint.nat c') hok $$ Hlb
  ihave #Hreach := kmLog_reached γ L j (by omega) (by omega) $$ HL
  ihave #Hstate : □ kmEtcdState γ e.rev pfx (underPfx pfx (stateAt L j)) $$ []
  · imodintro
    unfold kmEtcdState
    iexists L
    iframe HL
    ipureintro
    rw [hjr, hjz, Int.toNat_natCast]
    exact ⟨by omega, by omega, rfl⟩
  unfold rangeWatchEvOk
  isplitr
  · ipureintro
    rw [hk, hjr, hjz, ht]
    exact ⟨hkey, by omega, by omega, by split <;> simp⟩
  isplitr
  · rw [hjr]; iexact Hreach
  isplitr
  · iintro %hd
    have hd' : ev.del = true := by rw [ht] at hd; split at hd <;> simp_all
    isplitr
    · unfold etcdAbsent
      iexists underPfx pfx (stateAt L j)
      isplitr
      · iexact Hstate
      ipureintro
      intro v hv
      rw [hk]
      exact hdel hd' _ (mem_underPfx.1 hv).1
    iunfold kvValAt at Hkv
    icases Hkv with ⟨%ks, %vs, -, -, -, -, -, #Hv, #Hb, #Hl⟩
    unfold delKvAt
    iexists vs, ev.kv.value, ev.kv.lease
    iframe Hv Hb Hl
  iintro %hp
  have hp' : ev.del = false := by rw [ht] at hp; split at hp <;> simp_all
  iexists ev.kv
  iframe Hkv
  isplitr
  · ipureintro; exact ⟨hk.symm, hr.symm⟩
  iexists underPfx pfx (stateAt L j)
  isplitr
  · iexact Hstate
  ipureintro
  exact ⟨mem_underPfx.2 ⟨hput hp', hu _ hkey⟩, stateAtPfx_wf L j pfx⟩

theorem watchStateRespOk_close (σ : KVState) (o : OpFull) (c c' : w64)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel) :
    watchStateRespOk (GF := GF) o σ c c' v r ⊢ statusErrOk v.closeErr' ∗
      ⌜sint.Z c ≤ sint.Z c'⌝ := by
  unfold watchStateRespOk
  iintro (⟨%H, #He⟩ | %H | %H | ⟨%H, -⟩)
  · isplitr
    · iapply closeErrOk_status $$ He
    ipureintro; rw [H.2.1]; exact Int.le_refl _
  all_goals
    have hn : v.closeErr' = GoInterface.nil :=
      Classical.byContradiction fun h => H.1 (Or.inl h)
    isplitr
    · rw [hn]; iapply statusErrOk_nil
    ipureintro
  · rw [H.2.2.2]; exact Int.le_refl _
  · rw [H.2.2.2.2.1]; exact H.2.2.2.1
  · exact Int.le_of_lt H.2.2.2.1

theorem cursorWatchElem_of_km (γ : KMNames) (hnd : γ.NoDup) (γw : EtcdWatchNames) (pfx : GoString)
    (o : OpFull) (rev : w64) (hu : KeyRangeUnder pfx o.key o.base.rangeEnd)
    (i : Int) (v : go_etcd_io.etcd.client.v3.WatchResponse) :
    watchStateElemPD (GF := GF) γ.kv γw o (kmSeenW γ) iprop(True) i v ⊢
      cursorWatchElem (EM := etcdModelOfKV γ) γw pfx o rev i v := by
  unfold watchStateElemPD respAtP respAt watchStateRespOkP
  iintro ⟨%r, %σ, %c, %c', ⟨⟨#Hevs, -⟩, -⟩, #Hq, #Hi, #Hi', ⟨#Hok, -⟩, -⟩
  ihave ⟨#Hse, %Hle⟩ := watchStateRespOk_close σ o c c' v r $$ Hok
  unfold cursorWatchElem
  iexists r, c, c'
  iframe Hevs Hse Hi Hi'
  isplitr
  · ipureintro; exact Hle
  iintro !> %j %e %he %hrev
  iunfold watchStateRespOk at Hok
  icases Hok with (⟨%H, -⟩ | %H | %H | ⟨%H, #His⟩)
  · simp [H.2.2] at he
  · simp [H.2.1] at he
  · simp [isProgressNotify_events H.2.1] at he
  ihave #Hseen : □ kmSeenW γ σ $$ []
  · iapply Hq; ipureintro; exact ⟨H.1, Or.inl H.2.1⟩
  iunfold eventsIs at His
  icases His with ⟨%Hlen, #HiEv⟩
  have hj := List.getElem?_eq_some_iff.mp he
  obtain ⟨ev, hev⟩ : ∃ ev,
      (σ.rangeEvents o (sint.nat c + 1) (sint.nat c' + 1))[j]? = some ev :=
    ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact hj.choose)⟩
  ihave #He := HiEv $$ %j %e %ev %he %hev
  iapply km_range_event γ hnd pfx o rev hu c c' hrev σ H.2.2.2.2.2.2 e ev
    (List.mem_of_getElem? hev) $$ [$Hseen $He]

/-- **A watcher of the KV at the adapter**: every watch of a non-empty key, under any prefix, `[]` included. -/
theorem isCursorWatcher_of_km [_root_.Perennial.context.Assumptions] (w : Loc) (γ : KMNames) (hnd : γ.NoDup)
    (pfx : GoString) :
    kvWatcherW (GF := GF) w γ.kv ∗ kmInv γ ⊢
      isCursorWatcher (EM := etcdModelOfKV γ) (watcherIfaceOf w) pfx := by
  iintro ⟨#Hw, #Hinv⟩
  ihave #Hau := km_readW_au γ $$ Hinv
  unfold isCursorWatcher
  iintro !> %ctx %cs %key %sl %gs %rev %Φ !> ⟨#Hctx, #Hmd, #Hopts, %Hpre⟩ HΦ
  obtain ⟨hr, hnp, hrev, hne, hu, hsz⟩ := Hpre
  ihave #Hmd0 := Hmd
  iunfold metadata.outgoingCtxOkC at Hmd
  icases Hmd with ⟨%om, #Hom⟩
  iunfold kvWatcherW at Hw
  ihave #HW := Hw $$ %ctx %cs %om %key %sl %gs %rev %(kmSeenW γ)
  iapply HW $$ [] [HΦ]
  · isplitr
    · iapply EtcdGrove.context.watchCtx_of_isContext; isplitl [] <;> iassumption
    iframe #
    isplitr
    · ipureintro; exact ⟨OpFull.isRangeWatchP_of hr, hnp, hrev, hsz⟩
    iunfold kvReadAu at Hau
    iunfold kvAu at Hau
    iexact Hau
  inext
  rw [OpFull.watchNorm_of_ne _ hne]
  iintro %ch %γw ⟨#Hs, Hc, #Hi⟩
  iapply HΦ
  iexists watchStateElemPD γ.kv γw (opWatchModel key gs) (kmSeenW γ) iprop(True)
  iframe Hs Hc Hi
  iintro !> %i %v H
  iapply cursorWatchElem_of_km γ hnd γw pfx _ rev hu i v $$ H

end Perennial.EtcdGrove.client
