/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/etcd3/runWatchD.lean`. Lean-first.

k8s-dist K8-22 (the scope's step K8-6): `Apply.wp_proof`'s watch arm (stage E of 7f-6) on the shared KV: `runWatch`
with the read update `watchQD` (`dist/StoreWatch.lean`: each firing catches the store's invariant `kInvD` up over
the foreign revisions), committed as the model's observation at the invariant's state (`watchD_commit`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.runWatchD
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.runWatch
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreWatch
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 16384

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s k8s_dist
open github_com.anishathalye.porcupine go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj item mstore mcfg state)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions]

/-! ### The stream's revisions (k8s-dist K10-28 (d)): every event of the ideal stream is at most the state's
revision, so a watch's received non-error events name revisions of the state its read update fired at. -/

theorem sint_nat_le_uint_nat (w : w64) : sint.nat w ≤ uint.nat w := by
  have h2 : sint.nat w = (sint.Z w).toNat := rfl
  have h3 : uint.nat w = (uint.Z w).toNat := rfl
  rw [h2, h3]
  have : sint.Z w ≤ uint.Z w := by word
  omega

theorem kEvOfL_rv {Obj : Type} {dec : Dec Obj} {sel : Obj → Bool} {emp : Bool} {σ : KVState}
    {ev : mvcc.EvM} {e : KWEv Obj} (h : kEvOfL dec sel emp σ ev = some e) :
    e.rv = sint.nat ev.kv.modRev := by
  unfold kEvOfL at h
  simp only at h
  cases hx : kDecObj dec ev.kv.value <;>
    cases hp : ((kPrevAt σ ev).bind fun p => kDecObj dec p.value) <;>
    simp only [hx, hp, Option.bind_none, Option.bind_some] at h <;>
    (repeat' split at h) <;> (first | (cases h; rfl) | cases h)

theorem kTail_rv_le {Obj : Type} {dec : Dec Obj} {sel : Obj → Bool} {emp : Bool} {z : Obj}
    {σ : KVState} {inS : GoString → Bool} {c : Nat} {full : List (KWEv Obj)}
    (ht : KTail dec sel emp z σ inS c full) : ∀ e ∈ full, e.rv ≤ σ.rev := by
  induction ht with
  | nil c => intro e he; cases he
  | chg c r rest hcr hr _ ih =>
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨ev, hev, hs⟩ := List.mem_filterMap.1 he
      obtain ⟨-, r', -, hr', hm⟩ := kRangeEvsL_mem hev
      rw [kEvOfL_rv hs, hm]
      have := sint_nat_W64_le r'
      omega
    · exact ih e he
  | bm c p rest _ hp _ _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hp
    · exact ih e he

theorem kIdealL_rv_le {Obj : Type} {dec : Dec Obj} {sel : Obj → Bool} {emp : Bool} {z : Obj}
    {inS : GoString → Bool} {m : KWatchMode} {σ : KVState} {st : Nat} {full : List (KWEv Obj)}
    (ht : KTail dec sel emp z σ inS st full) (hst : m.forceInit = true → st ≤ σ.rev)
    (hcr : m.forceInit = true → ∀ v ∈ (σ.at st).kvs, uint.nat v.modRev ≤ σ.rev) :
    ∀ e ∈ kIdealL dec sel inS z m σ st full, e.rv ≤ σ.rev := by
  intro e he
  unfold kIdealL at he
  split at he
  · rename_i hf
    rcases List.mem_append.1 he with he | he
    · unfold kInitialL at he
      obtain ⟨v, hv, hs⟩ := List.mem_filterMap.1 he
      simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨o, -, hs⟩ := hs
      split at hs
      · cases hs
        have := hcr hf v (List.mem_filter.1 hv).1
        have := sint_nat_le_uint_nat v.modRev
        simp only
        omega
      · cases hs
    · rcases List.mem_append.1 he with he | he
      · split at he
        · rcases List.mem_singleton.1 he with rfl; exact hst hf
        · cases he
      · exact kTail_rv_le ht e he
  · exact kTail_rv_le ht e he

/-- A failed watch's answer names no revision. -/
theorem outRevsBelow_wFailed (x : Input) (hk5 : x.Kind' = W64 5) : OutRevsBelow (2 ^ 61) x wFailedOut := by
  refine ⟨by rw [show wFailedOut.RV' = W64 0 from rfl]; simp, fun _ h => by simp [wFailedOut] at h, fun h => absurd hk5 h⟩

/-- A watch's answer names the revisions of its non-error store events. -/
theorem outRevsBelow_wEvents (x : Input) (hk5 : x.Kind' = W64 5) (kes : List (KWEv DObj)) (wes : List WEv)
    (rsl : GoSlice) (hws : List.Forall₂ kWEvRel kes wes) (hokw : ∀ w ∈ wes, WEvOk w)
    (hb : ∀ e ∈ kNonErr kes, e.rv < 2 ^ 61) :
    OutRevsBelow (2 ^ 61) x (wEventsRawOut (encWEventsL wes) rsl) := by
  refine ⟨by rw [show (wEventsRawOut (encWEventsL wes) rsl).RV' = W64 0 from rfl]; simp, fun _ _ evs hd w hw ht => ?_, fun h => absurd hk5 h⟩
  rw [show (wEventsRawOut (encWEventsL wes) rsl).WEvents' = encWEventsL wes from rfl,
    decWEventsL_enc wes hokw] at hd
  cases hd
  obtain ⟨e, he, hr⟩ := forall₂_mem_right hws w hw
  have het : e.t ≠ 4 := by rw [← hr.1]; exact ht
  have hne : e ∈ kNonErr kes := List.mem_filter.2 ⟨he, by simpa using het⟩
  have := hb e hne
  rw [hr.2.1 het]
  show uint.nat (W64 (e.rv : Int)) < 2 ^ 61
  rw [W64_nat_lt e.rv (by omega)]
  exact this

set_option maxHeartbeats 3200000 in
theorem runWatchD.wp_proof (wp_runWatch : runWatch.spec (GF := GF) (hG := hG)) :
    runWatchD.spec (GF := GF) (hG := hG) := by
  intro _ _ γ sp c g0 γk γs γsh okS σ₀ l0 x Φ hc hpfx hrp hdi hvi htb hnr hmem hg hk5 HgenA hfl
  iintro %Φr ⟨#Hpkg, #Hpe, #Hst, #Hpfx, #Hinv, #Hl0, #Hsw, #Hwl, #Hrs, #Hca, Htt, HU⟩ HΦ
  have hcd : CfgD c := ⟨by rw [hc]; rfl, by simp only [StoreCfg.pfx, hpfx, hrp]; rfl⟩
  -- (stage E of 7f-6) a watch's answer is never `EOther`, its resource version parses small
  have hrv5 : x.Kind' = W64 5 → ∀ n, parseRVD x.MinRV' = some n → uint.Z n < 2 ^ 63 := by
    intro h5 n hn
    rcases HgenA with hu | hw
    · exact absurd h5 (by rcases hu.2.1 with h | h | h | h | h <;> rw [h] <;> decide)
    · cases hs : x.Skip'
      · obtain ⟨-, -, -, n0, hn0, hb, -⟩ := hw.2.2.2 hs
        rw [hn0] at hn; cases hn; word
      · rw [hw.2.2.1 hs] at hn; cases hn; decide
  have hioOk : ∀ y : Output, (x.Kind' = W64 5 → y.Err' ≠ W64 4) →
      ((⌜x.Kind' = W64 5 ∨ plainOut y = otherL⌝ ∨ k8s_correctness.rawOk x y) ∗
        (⌜x.Kind' ≠ W64 5⌝ ∨ k8s_correctness.wrawOk g0.st.rv x y) : IProp GF) ⊢
        (k8setcd3S (GF := GF) g0).ioOk (boxIn x) (boxOut y) :=
    fun y hy => by
      simp only [k8setcd3S]
      iintro ⟨Hr, Hw⟩
      iexists x, y
      iframe Hr Hw
      ipureintro
      exact ⟨rfl, rfl, fun h => ⟨hy h, hrv5 h⟩, HgenA, hfl⟩
  have hfinD : ∀ y : Output, y.Err' ≠ W64 4 →
      (y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200) → OutRevsBelow (2 ^ 61) x y →
      y.Raw'.Err' = GoInterface.nil →
      (∃ b, evsComp y.Raw'.Events' b) ∗ contAt g0 x y Φ ∗ threadTok ∗
        (⌜x.Kind' = W64 5 ∨ plainOut y = otherL⌝ ∨ k8s_correctness.rawOk x y) ∗
        (⌜x.Kind' ≠ W64 5⌝ ∨ k8s_correctness.wrawOk g0.st.rv x y) ⊢
        Φ #(boxOut y) ∗ ⌜y.WFailed' = false → ((decWEventsL y.WEvents').getD []).length ≤ 200⌝ ∗
          ⌜OutRevsBelow (2 ^ 61) x y⌝ ∗ threadTok ∗
          ⌜y.Raw'.Err' = GoInterface.nil⌝ ∗ ∃ b, evsComp y.Raw'.Events' b := by
    intro y hy hcap hrb hre
    iintro ⟨#Hc, HΦc, Htt, Hr, Hw⟩
    iframe Htt Hc
    isplitl [HΦc Hr Hw]
    rotate_left
    · ipureintro; exact ⟨hcap, hrb, hre⟩
    iapply HΦc $$ %y %rfl
    iapply hioOk y (fun _ => hy)
    iframe
  have Hw : GenInW x := HgenA.resolve_left (fun h => by
    rcases h.2.1 with h | h | h | h | h <;> rw [h] at hk5 <;> exact absurd hk5 (by decide))
  obtain ⟨-, -, -, hw⟩ := Hw
  obtain ⟨k, hk⟩ : ∃ k, k = (k8s.prepareKeyM go!"/objs" x.WKey' x.Recursive').getD [] := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (parseRVD x.MinRV').getD 0 := ⟨_, rfl⟩
  have hok : x.Skip' = false → prepareKeyM c.resourcePrefix x.WKey' x.Recursive' = some k ∧
      (c.pathPrefix ++ k).length ≤ opKeyMax ∧ c.S.parseRV x.MinRV' = some n ∧
      uint.Z n < 2 ^ 63 - 1 := by
    intro hs
    obtain ⟨-, hpk, hwl, n0, hn0, hn0b, -⟩ := hw hs
    obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.1 hpk
    have hkk : k = k0 := by rw [hk, hk0]; rfl
    have hnn : n = n0 := by rw [hn, hn0]; rfl
    subst hkk hnn
    refine ⟨by rw [hrp]; exact hk0, ?_, by rw [hc]; exact hn0, by word⟩
    have := prepareKeyM_length hk0
    rw [hpfx]; simp only [List.length_append]
    unfold opKeyMax; simp only [List.length_cons, List.length_nil] at *; omega
  ihave Hn0 := monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γ.ch
  imod Hn0 with #Hn0
  -- (k8s 7g) the read updates fire past the seeded revision `s0n`: the watch starts after the seeds
  obtain ⟨s0n, hs0n⟩ : ∃ s0n, s0n = uint.nat g0.st.rv := ⟨_, rfl⟩
  imod (kInvD_lb_seed γ c g0 γs γsh σ₀ hg) $$ Hinv with ⟨%ls, #Hls, %hls⟩
  icases (threadTok_level0 (GF := GF)).1 $$ Htt with ⟨Hlt, Htt⟩
  iapply wp_fupd
  wp_apply (wp_runWatch sp c γk x k n (fun lb σ => watchQD γ c (max lb s0n) σ) hc
    (fun lb σ => by
      iintro H
      ihave %h := watchQD_pure γ c _ σ $$ H
      ipureintro
      exact ⟨Nat.le_trans (Nat.le_max_left _ _) h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        h.2.2.2.2⟩)
    (fun lb lb' σ σ' => watchQD_same γ c _ _ σ σ') hnr htb hok) $$ [$Hlt] as %y %o %ok ⟨Hlt, Hy⟩
  · iframe #
    isplitr
    · imodintro
      iapply watchD_readAus γ c hcd g0 γk γs γsh okS σ₀ l0 hmem ls (max 0 s0n) (by rw [Nat.zero_max, hs0n]; exact hls)
      iframe #
    imodintro
    iintro %lb %σ #HQ
    iunfold watchQD at HQ
    icases HQ with ⟨%Hq, -, #Hlb⟩
    imodintro
    have hrev : σ.rev ≤ σ.changes.length := by
      unfold KVState.rev; rw [Hq.2.2.2.2.2.2.1]; simp
    have hmax : max σ.rev s0n = σ.rev :=
      Nat.max_eq_left (Nat.le_trans (Nat.le_max_right lb s0n) Hq.1)
    rw [hmax]
    iapply watchD_readAus γ c hcd g0 γk γs γsh okS σ₀ l0 hmem σ.changes σ.rev hrev
    iframe #
  ihave Htt := (threadTok_level0 (GF := GF)).2 $$ [Hlt Htt]
  · iframe
  -- the commit: the answer is accepted at the state then
  have Hcommit : ∀ (l : List (List mvcc.Change)) (P : Prop),
      (∀ (σe : KVState) (cf : linkv.PCfg HSt Input), l <+: σe.changes → KHistID γ σe →
        kvWfHist c σe → KRelH cf.st σe → cf.st.hist.length = σe.rev →
        watchOkL x y cf.st = true) →
      (∀ (σe : KVState) (cf : linkv.PCfg HSt Input), l <+: σe.changes → KHistID γ σe →
        kvWfHist c σe → KRelH cf.st σe → cf.st.hist.length = σe.rev → P) → y.Err' ≠ W64 4 →
      kInvD γ c g0 γs γsh σ₀ ∗ linUD γ g0 (boxIn x) Φ ∗ monoListLbOwn γ.ch l ⊢
        |={⊤}=> contAt g0 x y Φ ∗ ⌜P⌝ := by
    intro l P hw' hP' hE
    iintro ⟨#Hi, HU, #Hl⟩
    iapply watchD_commit γ c g0 γs γsh σ₀ x y hk5 hE l Φ P hw' hP'
    iframe Hi HU Hl
  icases Hy with (%Hy | ⟨%wes, %kes, %rs, %rsl, %Hy, #Hrs, Hseen⟩)
  · obtain ⟨rfl, rfl, -⟩ := Hy
    have hE : wFailedOut.Err' ≠ W64 4 := by
      unfold wFailedOut; rw [show (zero_val Output).Err' = W64 0 from rfl]; decide
    imod (Hcommit [] True (fun _ cf _ _ _ _ _ => by unfold watchOkL; simp [wFailedOut])
      (fun _ _ _ _ _ _ _ => trivial) hE) $$ [HU] with ⟨HΦc, -⟩
    · iframe Hinv Hn0 HU
    imodintro
    (try wp_auto)
    iapply HΦ
    iapply (hfinD _ hE (fun h => by simp [wFailedOut] at h) (outRevsBelow_wFailed x hk5) rfl)
    isplitr
    · rw [show wFailedOut.Raw'.Events' = slice.nil from rfl]
      iapply (evsRO_comp slice.nil []); iapply k8s_correctness.evsRO_nil
    iframe HΦc Htt
    isplitr
    · ileft; ipureintro; exact Or.inl hk5
    · iright; iunfold k8s_correctness.wrawOk; ileft; ipureintro; exact Or.inr rfl
  · obtain ⟨hsk, rfl, hwr, hlo, hws, hlen, hl200⟩ := Hy
    have hE : (wEventsRawOut (encWEventsL wes) rsl).Err' ≠ W64 4 := by
      unfold wEventsRawOut wEventsOut; rw [show (zero_val Output).Err' = W64 0 from rfl]; decide
    obtain ⟨hlk, hpk, -, n0, hn0, -, hin, hb, h1⟩ := hw hsk
    have hnn : n = n0 := by rw [hn, hn0]; rfl
    subst hnn
    obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.1 hpk
    have hkk : k = k0 := by rw [hk, hk0]; rfl
    subst hkk
    iunfold kSeen at Hseen
    icases Hseen with (%Herr | ⟨%lb, %lb0, %st, %σ, %σ0, #HQ, #HQ0, %Hss⟩)
    · -- only Error events
      have hall : ∀ w ∈ wes, w.t = 4 := by
        intro w hw0
        obtain ⟨e, he, hr⟩ := forall₂_mem_right hws w hw0
        have : e.t = 4 := by
          refine Classical.byContradiction fun hne4 => ?_
          have : e ∈ kNonErr kes := List.mem_filter.2 ⟨he, by simpa using hne4⟩
          rw [Herr] at this; cases this
        rw [hr.1, this]
      have hokw : ∀ w ∈ wes, WEvOk w := by
        intro w hw0
        obtain ⟨e, he, hr⟩ := forall₂_mem_right hws w hw0
        exact wevOk_of_rel hr (by have := hall w hw0; rw [hr.1] at this; omega) (hlen w hw0)
      have hfromE : k8s_correctness.WatchFromL g0.st.rv x wes := by
        have hne : nonErr wes = [] := by rw [nonErr_rel hws, Herr]; rfl
        unfold k8s_correctness.WatchFromL
        rw [hne]
        split <;> intro e he <;> simp at he
      have hdec := decWEventsL_enc wes hokw
      have hcap : (wEventsRawOut (encWEventsL wes) rsl).WFailed' = false →
          ((decWEventsL (wEventsRawOut (encWEventsL wes) rsl).WEvents').getD []).length ≤ 200 := by
        intro _
        rw [show (wEventsRawOut (encWEventsL wes) rsl).WEvents' = encWEventsL wes from rfl, hdec,
          Option.getD_some, hwr, List.length_map]
        exact hl200
      have hrb : OutRevsBelow (2 ^ 61) x (wEventsRawOut (encWEventsL wes) rsl) :=
        outRevsBelow_wEvents x hk5 kes wes rsl hws hokw (fun e he => by rw [Herr] at he; cases he)
      imod (Hcommit [] True (fun _ cf _ _ _ _ _ =>
          watchOkL_errs x _ cf.st wes n hn0 rfl hokw hall) (fun _ _ _ _ _ _ _ => trivial) hE)
        $$ [HU] with ⟨HΦc, -⟩
      · iframe Hinv Hn0 HU
      imodintro
      (try wp_auto)
      all_goals (try wp_auto)
      all_goals
        iapply HΦ
        iapply (hfinD _ hE hcap hrb rfl)
        isplitr
        · iapply (evsRO_comp _ rs); iExactEq Hrs; rfl
        iframe HΦc Htt
        isplitr
        · ileft; ipureintro; exact Or.inl hk5
        iright; iunfold k8s_correctness.wrawOk; iright; iexists rs
        isplitr
        · iExactEq Hrs; rfl
        ipureintro
        exact ⟨by rw [← hwr]; exact hdec, by rw [← hwr]; exact hfromE⟩
    · -- a stream from the start firing's state, received at the read firing's
      iunfold watchQD at HQ HQ0
      icases HQ with ⟨%Hq, %Hq61, #Hlb⟩
      icases HQ0 with ⟨%Hq0, -⟩
      obtain ⟨hstart, hs⟩ := Hss
      have ht4 : ∀ e ∈ kes, e.t ≤ 4 := hs.1
      have hokw : ∀ w ∈ wes, WEvOk w := by
        intro w hw0
        obtain ⟨e, he, hr⟩ := forall₂_mem_right hws w hw0
        exact wevOk_of_rel hr (ht4 e he) (hlen w hw0)
      have hs' : kStreamOk driverCodec.dec (selD x) (predEmptyL x) c.S.zero
          (kInScope (go!"/registry" ++ k) x.Recursive') (kModeOf (sieOfL x) x.Bookmarks' n) σ st
          kes := by
        have e1 : c.S.dec = driverCodec.dec := hcd.1
        have e2 : kScopeOf c k x.Recursive' = kInScope (go!"/registry" ++ k) x.Recursive' := by
          unfold kScopeOf; rw [hpfx]
        rw [← e1, ← e2]; exact hs
      have hst : uint.nat g0.st.rv ≤ st := by
        have h0r : uint.nat g0.st.rv ≤ σ0.rev := hs0n ▸ Nat.le_trans (Nat.le_max_right _ s0n) Hq0.1
        have hreq : (kModeOf (sieOfL x) x.Bookmarks' n).req = uint.nat n := rfl
        unfold kStartOk at hstart
        rw [hreq] at hstart
        split at hstart
        · omega
        · split at hstart
          · rcases hfl n hn0 with h | h
            · subst h; simp at *
            · omega
          · omega
      have hdec := decWEventsL_enc wes hokw
      have hcap : (wEventsRawOut (encWEventsL wes) rsl).WFailed' = false →
          ((decWEventsL (wEventsRawOut (encWEventsL wes) rsl).WEvents').getD []).length ≤ 200 := by
        intro _
        rw [show (wEventsRawOut (encWEventsL wes) rsl).WEvents' = encWEventsL wes from rfl, hdec,
          Option.getD_some, hwr, List.length_map]
        exact hl200
      have hrb : OutRevsBelow (2 ^ 61) x (wEventsRawOut (encWEventsL wes) rsl) := by
        refine outRevsBelow_wEvents x hk5 kes wes rsl hws hokw (fun e he => ?_)
        obtain ⟨-, hst', full, ht, hpre⟩ := hs'
        have hkw : KHistW σ := khistW_ofD c hcd γ σ Hq.2.2.1 Hq.2.2.2.2.2.2
        have hle := kIdealL_rv_le ht hst' (fun hf v hv => by
          have := crOk σ hkw (by omega) st (hst' hf) v hv
          have := hst' hf
          omega) e (hpre.subset he)
        omega
      imod (Hcommit σ.changes (k8s_correctness.WatchFromL g0.st.rv x wes)
        (fun σe cf hpre hkh hwh hrel hlen' => by
          obtain ⟨hsame, hle⟩ := sameHist_of_khistD Hq.2.2.2.2.2.2 hkh hpre
          exact watchOkL_stream_commit x k n hk0 hlk hn0 hin hb h1.1 kes wes hws hokw c.S.zero
            σ σ0 σe st hsame hle Hq0.2.2.2.2.2.2.2.2.2 hstart hs' cf.st hrel hlen'
            (khistW_ofD c hcd γ σe hwh hkh))
        (fun σe cf hpre hkh hwh hrel hlen' => by
          obtain ⟨hsame, hle⟩ := sameHist_of_khistD Hq.2.2.2.2.2.2 hkh hpre
          exact watchFromL_of_kStreamOk g0.st.rv x cf.st σe σ0 k n
            (kModeOf (sieOfL x) x.Bookmarks' n) (selD x) (predEmptyL x) c.S.zero st kes wes
            hrel hlen' (khistW_ofD c hcd γ σe hwh hkh) hk0 hlk (fun _ => rfl)
            (fun he o => selD_of_empty x he o) (kModeOk_of x n hb h1.1)
            Hq0.2.2.2.2.2.2.2.2.2 hstart (kStreamOk_hist hsame hle hs') hws hst) hE)
        $$ [HU] with ⟨HΦc, %hfromE⟩
      · iframe Hinv Hlb HU
      imodintro
      (try wp_auto)
      all_goals (try wp_auto)
      all_goals
        iapply HΦ
        iapply (hfinD _ hE hcap hrb rfl)
        isplitr
        · iapply (evsRO_comp _ rs); iExactEq Hrs; rfl
        iframe HΦc Htt
        isplitr
        · ileft; ipureintro; exact Or.inl hk5
        iright; iunfold k8s_correctness.wrawOk; iright; iexists rs
        isplitr
        · iExactEq Hrs; rfl
        ipureintro
        exact ⟨by rw [← hwr]; exact hdec, by rw [← hwr]; exact hfromE⟩
end proof

end k8s_etcd3
end EtcdGrove
end Perennial
