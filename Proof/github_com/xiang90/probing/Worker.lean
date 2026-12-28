/-
Each tick probes the pinned endpoint, advancing modulo the nonempty list on
failure. The worker stops its ticker once it observes cancellation.
-/
module

public import Spec.github_com.xiang90.probing.Worker
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ProbeAddr
public import Spec.github_com.xiang90.probing.Record
public import Perennial.Spec.time.Ticker__Stop
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Spec.fmt.ErrorfPlain

@[expose] public section
noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- Since i is strictly below the signed slice length, incrementing it does
not overflow, and the signed remainder is in bounds. -/
private theorem next_in_bounds (i n : w64) (hi : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z n) :
    0 ≤ sint.Z (BitVec.srem (i + W64 1) n) ∧ sint.Z (BitVec.srem (i + W64 1) n) < sint.Z n := by
  have hn : 0 < sint.Z n := by omega
  have hp : 0 ≤ sint.Z (i + W64 1) := by word
  have hr : sint.Z (BitVec.srem (i + W64 1) n) =
      (sint.Z (i + W64 1) % sint.Z n) := by
    change (BitVec.srem _ _).toInt = _
    rw [BitVec.toInt_srem, Int.tmod_eq_emod_of_nonneg hp]
  rw [hr]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

set_option hygiene false in
local macro "advance_probe" : tactic => `(tactic| (
  simp only [show sint.Z endpoints.len ≠ 0 by omega, ↓reduceIte]
  wp_auto
  wp_for_post
  iexists _
  iframe
  ipureintro
  have hn := next_in_bounds i endpoints.len hb
  word))

theorem probing.prober.worker.wp_proof
    {fresh : GoInterface → IProp GF} {decoder : Loc → IProp GF}
    (hGet : probing.getProbe.spec (GF := GF) (hG := hG))
    (hTrip : probing.tripProbe.spec (hG := hG) fresh)
    (hNewDecoder : probing.newProbeDecoder.spec (hG := hG) fresh decoder)
    (hDecode : probing.decodeProbe.spec (hG := hG) decoder)
    (hClose : http.RespCloseAny_spec (GF := GF))
    (hError : fmt.ErrorfPlain.spec (GF := GF) (hG := hG))
    (hStop : time.Ticker.Stop.spec (GF := GF) (hG := hG))
    (hNow : time.Now.spec (GF := GF) (hG := hG))
    (hSince : time.Since.spec (GF := GF) (hG := hG))
    (hRecord : probing.status.record.spec (GF := GF) (hG := hG))
    (hFailure : probing.status.recordFailure.spec (GF := GF) (hG := hG)) :
    probing.prober.workerSpec (GF := GF) (hG := hG) := by
  intro pp ep sp tp p s t tch γt endpoints ss rt hne hplain
  iintro ⟨#Hpkg, #Hdirect, #Haddrs, Hp, Hep, Hs, Ht, #Htr, #Hrt, #Hobs, #Htick, Heps⟩
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hobs' := Hobs
  iunfold probing.observed at Hobs'
  icases Hobs' with ⟨%sc, %γs, #Hstop, #Hb, -⟩
  ihave #Htick' := Htick
  iunfold time.isTicker at Htick'
  icases Htick' with ⟨#HtC, #HtI, #HtR, #Htbag⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Heps
  simp only [List.length_map] at Hlen
  ipersist Hp
  ipersist Hep
  ipersist Hs
  ipersist Ht
  ipersist Heps
  rcases rt with tr | _
  case nil =>
    iunfold probing.rtProbeOk at Hrt
    icases Hrt with ⟨%_, %he, -⟩
    contradiction
  unfold probing.prober.worker
  wp_auto
  ihave IH : iprop(∃ i : w64, pinned_ptr ↦ i ∗ ⌜0 ≤ sint.Z i ∧ sint.Z i < ss.length⌝) $$ [pinned]
  · iexists (W64 0)
    iframe; ipureintro
    simpa using List.length_pos_iff.mpr hne
  wp_for_core
  first
    | wp_auto_lc 2
    | (wp_auto_lc 1; irename Hlc1 => HlcA; cleanup_bool_decide; wp_auto_lc 1;
       irename Hlc1 => Hlc2; irename HlcA => Hlc1)
  try cleanup_bool_decide
  try wp_auto
  icases IH with ⟨%i, Hi, %hi⟩
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- Tick. The same in-bounds URL is used for the request and any diagnostic.
    simp only [chan.blockingClausePre]
    iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Htbag
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Htbag
    inext
    iintro %tm -
    wp_auto
    imod machineClockLb_min with #Hclock
    wp_apply (hNow _) $$ [$Hclock] as %start -
    have hb : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z endpoints.len := by word
    simp only [hb]
    list_elem ss (sint.nat i) as u
    have hu := hplain u (List.mem_of_getElem? Hu_lookup)
    wp_apply (wp_load_slice_index endpoints (sint.Z i) (ss.map fun x => x ++ go!"/raft/probing")
      DFrac.discard (u ++ go!"/raft/probing") hi.1) $$ [] as -
    · iframe #; ipureintro
      change (ss.map _)[sint.nat i]? = _
      rw [List.getElem?_map, Hu_lookup]; rfl
    wp_apply (hGet u hu) as %r ⟨Hr, Hstream, #Hctx⟩
    ihave ⟨%P, #Haddr, -, -⟩ := probing.probeAddr ss (sint.nat i) u hplain Hu_lookup $$ Haddrs
    wp_apply (hTrip u tr r P hu) $$ [$Hrt $Haddr $Hr $Hstream $Hctx] as %resp %err Hresp
    icases Hresp with (⟨%herr, #He⟩ | ⟨%herr, %code, %msg, %rd, #Hcode, #Hmsg, #Hbody, Hrights⟩)
    · rcases err with e | _
      · wp_auto
        wp_apply (hFailure s _) $$ [$Hobs $He]
        advance_probe
      contradiction
    subst err
    wp_auto
    wp_if_destruct
    · -- HTTP 200. Even when decoding fails, close before changing endpoints.
      try wp_auto
      iunfold probing.probeBody at Hrights
      simp only [↓reduceIte] at *
      icases Hrights with ⟨#Hclose, Hfresh⟩
      wp_apply (hNewDecoder rd) $$ [$Hfresh] as %d Hd
      wp_apply (hDecode d _) $$ [$Hdirect $Hd $hh] as %de ⟨#Hde, %v, Hhh⟩
      wp_apply (hClose _ rd rfl) $$ [$Hclose] as %_ -
      iStructNamed Hhh
      rcases de with de | _
      · wp_auto
        wp_apply (hFailure s _) $$ [$Hobs $Hde]
        advance_probe
      wp_auto
      cases hOk : v.OK' <;> wp_auto
      · wp_apply (hFailure s _) $$ [$Hobs $Hde]
        advance_probe
      wp_apply (hSince _ start) $$ [$Hclock] as %elapsed -
      wp_apply (hRecord _ _ _) $$ [$Hobs]
      wp_for_post
      iexists i
      iframe
      ipureintro; exact hi
    -- Other response codes are reported as local errors and never decoded.
    try wp_auto
    simp only [hb]
    wp_apply (wp_load_slice_index endpoints (sint.Z i) (ss.map fun x => x ++ go!"/raft/probing")
      DFrac.discard (u ++ go!"/raft/probing") hi.1) $$ [] as -
    · iframe #; ipureintro
      change (ss.map _)[sint.nat i]? = _
      rw [List.getElem?_map, Hu_lookup]; rfl
    wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #msg,
      interface.mkOk go.string #(u ++ go!"/raft/probing")]
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply hError _ _ _ _ (by refine ⟨_, rfl, ?_⟩; decide) $$ [Hsl] as %x ⟨-, %txt, -, -, #HE⟩
    · iframe; fmt_args_ok
    iunfold probing.probeBody at Hrights
    simp only [↓reduceIte, *]
    icases Hrights with ⟨%P, HP, Hclose⟩
    wp_apply Hclose $$ [$HP] as %_ -
    ihave #HErr := http.errorString_errStrOk _ _ $$ HE
    wp_apply (hFailure s _) $$ [$Hobs $HErr]
    advance_probe
  -- Cancellation. A simultaneous tick can choose either branch.
  iapply BigAndL.bigAndL_singleton.2
  simp only [chan.blockingClausePre]
  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, sc, γs
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownBroadcastChan_is_chan $$ Hb
  iapply broadcast_chan_receive _ _ _ _ _ $$ Hb
  iintro ⟨-, -⟩
  wp_auto
  wp_apply hStop t $$ []
  · iexists tch, γt; iexact Htick
  wp_for_post
  · itrivial

end proof
end EtcdGrove
end Perennial
