/- Lean-first (no Rocq counterpart).

Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/WellFormed.lean`: every check in Go's
order, each failing one returning a fresh `fmt.Errorf` error (not `nil`); when all pass, `d.WellFormed`.
The store's checks hold of the true sums and products (`storeOk_of`: the non-negative counts and the
`n ∈ [1, 2^31)` bound rule out Go's wrapping); the `seen` map holds the members' addresses and the client
machine addresses checked so far (`seenOk`), the members' distinct by the cluster's `WellFormed`. The
`fmt` argument lemmas and `err_exit` are etcd-dist's `deployment/WellFormed.lean`'s (a proof module, not
importable). Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.AddrCount
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.WellFormed
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.AddrOk
public import Spec.fmt.ErrorfStrs
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.k8s

section argok
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

/-- An argument `fmt` formats safely: `nil` or a well-formed basic value. -/
def argOkP (a : GoInterface) : Prop := a = GoInterface.nil ∨ ∃ ii, a = interface.ok ii ∧ fmt.ArgWf ii

theorem argOkP_set {l : List GoInterface} {n : Nat} {x : GoInterface} (hl : ∀ a ∈ l, argOkP a)
    (hx : argOkP x) : ∀ a ∈ l.set n x, argOkP a :=
  fun a ha => (List.mem_or_eq_of_mem_set ha).elim (hl a) (fun h => h ▸ hx)

theorem argOkP_cons {l : List GoInterface} {x : GoInterface} (hx : argOkP x) (hl : ∀ a ∈ l, argOkP a) :
    ∀ a ∈ x :: l, argOkP a := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hx
  · exact hl a ha

theorem argOkP_nil : ∀ a ∈ ([] : List GoInterface), argOkP a := fun _ ha => absurd ha List.not_mem_nil

theorem argOkP_nilv : argOkP GoInterface.nil := Or.inl rfl

end argok

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

theorem argOkP_string (x : GoString) : argOkP (interface.mkOk go.string #x) :=
  Or.inr ⟨_, rfl, argWf_string (hG := hG) (sem := sem) x⟩

/-- `fmt.Errorf` of a format the model follows, of `nil`s and basic values (`fmt.ErrorfStrs.spec`, nothing lent). -/
theorem errorf_basic (hErrorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG)) (format : GoString) (args_sl : GoSlice)
    (args : List GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ args_sl ↦* args ∗
        ⌜(_root_.Perennial.fmt.fmtDirectives format).isSome = true⌝ ∗ ⌜∀ a ∈ args, argOkP a⌝ }}
      (App (App (Val (@! _root_.Perennial.fmt.Errorf)) (Val #format)) (Val #args_sl))
    {{ (err : GoInterfaceOk), RET #(interface.ok err); True }} := by
  wp_start_folded as ⟨Hsl, %hf, %ha⟩
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 hf
  wp_apply hErrorf format args_sl args (DFrac.own 1) (DFrac.own 1) (fun _ => none) ds hds (fmt.strArgsAt_basic _ ds args ha)
    $$ [Hsl] as %e -
  · iframe Hsl
    iapply fmt.bytesOwn_noLent
  iapply HΦ
  itrivial

theorem sum_ok (a b : w64) (ha : ¬sint.Z a < sint.Z (W64 0)) (hb : ¬sint.Z b < sint.Z (W64 0))
    (h1 : ¬sint.Z (a + b) < sint.Z (W64 1)) : sint.Z (a + b) = sint.Z a + sint.Z b := by
  word

theorem mul_ok (a b : w64) (ha : 0 ≤ sint.Z a) (hb : 0 ≤ sint.Z b) (ha' : sint.Z a < 2 ^ 31)
    (hb' : sint.Z b < 2 ^ 29) : sint.Z (a * b) = sint.Z a * sint.Z b ∧ sint.Z a * sint.Z b < 2 ^ 60 := by
  have hm : sint.Z a * sint.Z b < 2 ^ 60 := by
    calc sint.Z a * sint.Z b ≤ sint.Z a * (2 ^ 29) := Int.mul_le_mul_of_nonneg_left (by omega) ha
      _ < 2 ^ 31 * 2 ^ 29 := Int.mul_lt_mul_of_pos_right ha' (by decide)
      _ = 2 ^ 60 := by decide
  refine ⟨?_, hm⟩
  have h0 : 0 ≤ sint.Z a * sint.Z b := Int.mul_nonneg ha hb
  word

/-- **The store workload's checks** (Go's): they hold of the true sums and products. -/
theorem storeOk_of (w : Workload) (hk : w.kind = W64 0)
    (hc : ¬sint.Z w.clients < sint.Z (W64 0)) (hw : ¬sint.Z w.watchers < sint.Z (W64 0))
    (ho : ¬sint.Z w.ops < sint.Z (W64 0)) (hwo : ¬sint.Z w.wops < sint.Z (W64 0))
    (hn1 : ¬sint.Z (w.clients + w.watchers) < sint.Z (W64 1))
    (hn2 : ¬sint.Z (W64 2147483648) ≤ sint.Z (w.clients + w.watchers))
    (ha1 : ¬sint.Z w.apiservers < sint.Z (W64 1))
    (ha2 : ¬sint.Z (w.clients + w.watchers) < sint.Z w.apiservers)
    (hops : ¬sint.Z (W64 536870912) ≤ sint.Z w.ops)
    (hwops : ¬sint.Z (W64 536870912) ≤ sint.Z w.wops)
    (hprod : ¬sint.Z (W64 281474976710656) ≤
      sint.Z (w.clients * w.ops + w.watchers * w.wops)) :
    w.StoreOk ∧ sint.Z (w.clients + w.watchers) = w.storeClients := by
  have hs := sum_ok _ _ hc hw hn1
  have e0 : sint.Z (W64 0) = 0 := rfl
  have e1 : sint.Z (W64 1) = 1 := rfl
  have e31 : sint.Z (W64 2147483648) = 2 ^ 31 := rfl
  have e29 : sint.Z (W64 536870912) = 2 ^ 29 := rfl
  have e48 : sint.Z (W64 281474976710656) = 2 ^ 48 := rfl
  rw [e0] at hc hw ho hwo
  rw [e1] at hn1 ha1
  rw [e31] at hn2
  rw [e29] at hops hwops
  rw [e48] at hprod
  obtain ⟨m1, b1⟩ := mul_ok w.clients w.ops (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m2, b2⟩ := mul_ok w.watchers w.wops (by omega) (by omega) (by omega) (by omega)
  have hsum : sint.Z (w.clients * w.ops + w.watchers * w.wops) =
      sint.Z (w.clients * w.ops) + sint.Z (w.watchers * w.wops) := by
    have h0 : 0 ≤ sint.Z w.clients * sint.Z w.ops := Int.mul_nonneg (by omega) (by omega)
    have h0' : 0 ≤ sint.Z w.watchers * sint.Z w.wops := Int.mul_nonneg (by omega) (by omega)
    word
  unfold Workload.StoreOk Workload.storeClients
  refine ⟨⟨hk, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩, hs⟩

theorem idx_lt_of (s : GoSlice) (j len : Nat) (hl : len = sint.nat s.len) (h0l : 0 ≤ sint.Z s.len)
    (hj : j < len) :
    sint.Z (W64 (j : Int)) < sint.Z s.len ∧ 0 ≤ sint.Z (W64 (j : Int)) ∧ (sint.Z (W64 (j : Int))).toNat = j ∧
      W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by
  refine ⟨by word, by word, by word, by word⟩

theorem idx_ge_of (s : GoSlice) (j len : Nat) (hl : len = sint.nat s.len) (h0l : 0 ≤ sint.Z s.len)
    (hj : j = len) : ¬ sint.Z (W64 (j : Int)) < sint.Z s.len := by
  word

/-- What Go's `WellFormed` puts in `seen` for a member: its peer, client and health address, the last one empty
when the member does not serve its health endpoints. -/
def seenAddrs (m : etcd_dist.Member) : List GoString := [m.peer, m.client, m.health]

/-- The non-empty strings among what `seen` holds for the members are among the members' addresses, and
conversely. -/
theorem mem_seenAddrs (ms : List etcd_dist.Member) {k : GoString} (hk : k ≠ []) :
    k ∈ ms.flatMap seenAddrs ↔ k ∈ ms.flatMap etcd_dist.Member.addrs := by
  simp only [List.mem_flatMap]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  unfold seenAddrs etcd_dist.Member.addrs etcd_dist.Member.healthAddrs
  split
  · next h => simp [h, hk]
  · simp

/-- The `seen` map holds the members' addresses `base` and the client machine addresses `ck` checked so
far: all distinct, and each of `ck` valid and short. It says nothing of the empty string, which is in the map
when a member does not serve its health endpoints, and which is no valid address. -/
def seenOk (mp : GMap GoString Bool) (base ck : List GoString) : Prop :=
  (∀ k, k ≠ [] → mp !! k = if k ∈ base ++ ck then some true else none) ∧ (base ++ ck).Nodup ∧
    ∀ a ∈ ck, Net.addrOk a = true ∧ a.length ≤ etcd_dist.typed.maxLen

theorem seenOk_insert (mp : GMap GoString Bool) (base ck : List GoString) (a : GoString)
    (h : seenOk mp base ck) (hn : a ∉ base ++ ck) (ha : Net.addrOk a = true)
    (hl : a.length ≤ etcd_dist.typed.maxLen) :
    seenOk (<[a := true]> mp) base (ck ++ [a]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun k hk0 => ?_, ?_, fun x hx => ?_⟩
  · by_cases hk : k = a
    · subst hk; simp
    · rw [lookup_insert_ne mp true (Ne.symm hk), h1 k hk0]
      simp only [List.mem_append, List.mem_singleton, hk, or_false, ← List.append_assoc]
  · rw [← List.append_assoc, List.nodup_append]
    refine ⟨h2, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy; exact hn hx
  · rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h3 x hx
    · exact ⟨ha, hl⟩

theorem strlen_le (n k : Nat) (hn : n < 2 ^ 63) (hk : k < 2 ^ 63)
    (h : ¬ sint.Z (W64 (n : Int)) > sint.Z (W64 (k : Int))) : n ≤ k := by
  word

theorem idx2 (j : Nat) (hj : j < 2) :
    sint.Z (W64 (j : Int)) < sint.Z (W64 2) ∧ 0 ≤ sint.Z (W64 (j : Int)) ∧ (sint.Z (W64 (j : Int))).toNat = j ∧
      W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by
  refine ⟨by word, by word, by word, by word⟩

theorem idx2_end (j : Nat) (hj : j = 2) : ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 2) := by
  subst hj; decide

theorem len_eq_Z (n : Nat) (s : w64) (z : Int) (h : n = sint.nat s) (hz : sint.Z s = z) (h0 : 0 ≤ z) :
    (n : Int) = z := by
  subst h; subst hz; word

set_option hygiene false in
/-- A check fails: `fmt.Errorf(format, args...)` (a fresh error, not `nil`) is returned. -/
local macro "err_exit" : tactic => `(tactic| (
  (try wp_auto)
  first
    | (wp_apply (errorf_basic hErrorf _ slice.nil []) $$ [] as %e -
       · isplitl
         · iapply ownSlice_nil
         · ipureintro; exact ⟨by rfl, argOkP_nil⟩)
    | (wp_apply wp_slice_literal
       isplitr
       · ipureintro; rfl
       iintro %asl ⟨Hasl, -⟩
       wp_apply (errorf_basic hErrorf) $$ [Hasl] as %e -
       · iframe Hasl
         ipureintro
         refine ⟨by rfl, ?_⟩
         repeat' (first
           | exact argOkP_nil
           | exact argOkP_nilv
           | exact argOkP_string (hG := hG) (sem := sem) _
           | apply argOkP_set
           | apply argOkP_cons))
  (try wp_auto)
  repeat wp_for_post
  iapply HΦ
  ipureintro; intro h; cases h))

theorem WellFormed.wp_proof
    (hWF : etcd_dist.WellFormed.spec (GF := GF) (hG := hG))
    (hAddr : etcd_dist.AddrOk.spec (GF := GF) (hG := hG))
    (hAddrCount : AddrCount.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.ErrorfStrs.spec (GF := GF) (hG := hG)) :
    WellFormed.spec (GF := GF) (hG := hG) := by
  intro v d hfips
  wp_start as #Hd
  wp_auto
  iunfold deploymentRepr at Hd
  icases Hd with ⟨#Hc, %hsw, %hcw, #Hsa, #Hca⟩
  wp_apply (hWF v.Cluster' d.cluster hfips) $$ [Hc] as %e1 %he1
  · iframe #
  rcases e1 with ei | _
  · wp_auto
    iapply HΦ
    ipureintro; intro h; cases h
  have hcwf := he1 rfl
  wp_auto
  iunfold etcd_dist.deploymentRepr at Hc
  icases Hc with ⟨#Hm, %htok, %hcfg, #Hw, -, %ss, #Hn, #Hns⟩
  ihave %Hlw := ownSlice_len _ _ _ $$ Hw
  rw [List.length_map] at Hlw
  rw [hcfg]
  rcases hau : d.cluster.cfg.auth with _ | _
  rotate_left
  · simp only [etcd_dist.ServerCfg.val, hau]
    err_exit
  simp only [etcd_dist.ServerCfg.val, hau]
  (try wp_auto)
  simp only [hcfg, etcd_dist.ServerCfg.val]
  wp_if_destruct <;> (try err_exit)
  have hret := Hif
  (try wp_auto)
  wp_if_destruct <;> (try err_exit)
  have hwl := Hif
  (try wp_auto)
  rw [hsw]
  simp only [Workload.val]
  repeat' wp_if_destruct
  all_goals (try contradiction)
  all_goals (try err_exit)
  rename_i _ _ hk _ hc hw ho hwo hn1 hn2 ha1 ha2 hops hwops hprod hck
  have hcr := Hif
  obtain ⟨hstore, hsum⟩ := storeOk_of _ hk hc hw ho hwo hn1 hn2 ha1 ha2 hops hwops hprod
  rw [hcw] at hck hcr
  simp only [Workload.val] at hck hcr
  ihave %Hls := ownSlice_len _ _ _ $$ Hsa
  ihave %Hlc := ownSlice_len _ _ _ $$ Hca
  have hac1 : distAddrCount d.storeW.val = d.storeW.clients + d.storeW.watchers := by
    simp [distAddrCount, Workload.val, hk]
  have hac2 : distAddrCount d.compW.val = W64 5 := by
    simp [distAddrCount, distNodeCount, Workload.val, hck]
  wp_apply hAddrCount
  rw [hsw, hac1]
  wp_if_destruct <;> (try err_exit)
  have hlen1 := Hif
  (try wp_auto)
  wp_apply hAddrCount
  rw [hcw, hac2]
  wp_if_destruct <;> (try err_exit)
  have hlen2 := Hif
  (try wp_auto)
  wp_apply (wp_map_make1 (K := GoString) (V := Bool)) as %sm Hsm
  (try wp_auto)
  ihave %Hlm := ownSlice_len _ _ _ $$ Hm
  rw [List.length_map] at Hlm
  unfold slice.forRange
  (try wp_auto)
  ihave HI : (∃ (j : Nat) (mv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Member) (mp : GMap GoString Bool),
      "i" ∷ i_ptr ↦ W64 j ∗ "m" ∷ m_ptr ↦ mv ∗ "Hsm" ∷ sm ↦$ mp ∗
      "%Hj" ∷ ⌜j ≤ d.cluster.members.length ∧
        ∀ k, mp !! k = if k ∈ (d.cluster.members.take j).flatMap seenAddrs
          then some true else none⌝ : IProp GF) $$ [i m Hsm]
  · iexists 0, _, ∅
    iframe
    ipureintro
    exact ⟨by omega, fun k => by simp⟩
  wp_for HI
  obtain ⟨Hj1, Hj2⟩ := Hj
  by_cases hj : j < d.cluster.members.length
  · obtain ⟨hc, h0, hsj, hw⟩ := idx_lt_of _ _ _ Hlm.1 Hlm.2 hj
    simp only [decide_eq_true hc, eq_self_iff_true, decide_true, ↓reduceIte]
    (try wp_auto)
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    obtain ⟨mm, hmm⟩ : ∃ x, d.cluster.members[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    have hx : (d.cluster.members.map etcd_dist.Member.val)[j]? = some (etcd_dist.Member.val mm) := by
      simp [hmm]
    wp_apply (wp_load_slice_index v.Cluster'.Members' (sint.Z (W64 (j : Int)))
      (d.cluster.members.map etcd_dist.Member.val) DFrac.discard (etcd_dist.Member.val mm) h0) $$ [] as -
    · iframe #; ipureintro; rw [hsj]; exact hx
    (try wp_auto)
    wp_apply wp_mapInsert $$ [Hsm] as Hsm
    · iframe
    (try wp_auto)
    wp_apply wp_mapInsert $$ [Hsm] as Hsm
    · iframe
    (try wp_auto)
    wp_apply wp_mapInsert $$ [Hsm] as Hsm
    · iframe
    (try wp_auto)
    wp_for_post
    iframe
    iexists (j + 1), _, _
    rw [hw]
    iframe
    ipureintro
    refine ⟨by omega, fun k => ?_⟩
    have e : (d.cluster.members.take (j + 1)).flatMap seenAddrs =
        (d.cluster.members.take j).flatMap seenAddrs ++ [mm.peer, mm.client, mm.health] := by
      rw [List.take_add_one, hmm]; simp [seenAddrs]
    rw [e]
    by_cases hk0 : k = mm.health
    · subst hk0; simp
    rw [lookup_insert_ne _ true (Ne.symm hk0)]
    by_cases hk1 : k = mm.client
    · subst hk1; simp
    rw [lookup_insert_ne _ true (Ne.symm hk1)]
    by_cases hk2 : k = mm.peer
    · subst hk2; simp
    rw [lookup_insert_ne _ true (Ne.symm hk2), Hj2 k]
    simp [hk0, hk1, hk2]
  · have hjl : j = d.cluster.members.length := by omega
    have hc := idx_ge_of _ _ _ Hlm.1 Hlm.2 hjl
    simp only [decide_eq_false hc, false_neq_true, decide_false, decide_true, Bool.false_eq_true,
      ↓reduceIte]
    subst hjl
    rw [List.take_length] at Hj2
    (try wp_auto)
    wp_apply wp_slice_literal
    try (isplitr; (ipureintro; rfl))
    iintro %lit ⟨Hlit, -⟩
    simp only [go.arrayLiteralSize, List.foldl]
    imod ownSlice_persist _ _ _ $$ Hlit with #Hlit0
    ihave #Hlit : (slice.mk lit (W64 2) (W64 2) ↦*□ [v.StoreAddrs', v.CompAddrs'] : IProp GF) $$ [Hlit0]
    · iExactEq Hlit0; rfl
    iclear Hlit0
    ihave %Hll := ownSlice_len _ _ _ $$ Hlit
    have hmn : d.memberAddrs.Nodup := by
      unfold Deployment.memberAddrs
      have h := (etcd_dist.Deployment.WellFormed.addrs hcwf).1
      unfold etcd_dist.Deployment.addrs at h
      exact (List.nodup_append.1 h).1
    (try wp_auto)
    ihave HO : (∃ (j : Nat) (avs : GoSlice) (mp : GMap GoString Bool),
        "i" ∷ i_ptr ↦ W64 j ∗ "Has" ∷ as_ptr ↦ avs ∗ "Hsm" ∷ sm ↦$ mp ∗
        "%Hj" ∷ ⌜j ≤ 2 ∧ seenOk mp d.memberAddrs (([d.storeAddrs, d.compAddrs].take j).flatten)⌝ :
        IProp GF) $$ [i «as» Hsm]
    · iexists 0, _, mp
      iframe
      ipureintro
      refine ⟨by omega, fun k hk0 => by
          rw [Hj2 k]; simp only [mem_seenAddrs _ hk0, Deployment.memberAddrs, List.take_zero, List.flatten_nil,
            List.append_nil], by simpa using hmn,
        fun a ha => by simp at ha⟩
    wp_for HO
    obtain ⟨Hj1, Hok⟩ := Hj
    simp only [show (max (max (0 + 1 + 1) 0) 0 : Int) = 2 from rfl]
    by_cases hj : j < 2
    · obtain ⟨hc, h0, hsj, hw⟩ := idx2 j hj
      simp only [decide_eq_true hc, eq_self_iff_true, decide_true, ↓reduceIte]
      (try wp_auto)
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨sj, hsjl⟩ : ∃ x, [v.StoreAddrs', v.CompAddrs'][j]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by simpa using hj)⟩
      obtain ⟨ls, hls⟩ : ∃ x, [d.storeAddrs, d.compAddrs][j]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by simpa using hj)⟩
      ihave #Hsj : (sj ↦*□ ls : IProp GF) $$ []
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hsjl hls <;>
          subst hsjl hls <;> iassumption
      wp_apply (wp_load_slice_index (slice.mk lit (W64 2) (W64 2)) (sint.Z (W64 (j : Int)))
        [v.StoreAddrs', v.CompAddrs'] DFrac.discard sj h0) $$ [] as -
      · iframe #; ipureintro; rw [hsj]; exact hsjl
      (try wp_auto)
      ihave %Hlsj := ownSlice_len _ _ _ $$ Hsj
      have htk : ([d.storeAddrs, d.compAddrs].take (j + 1)).flatten =
          ([d.storeAddrs, d.compAddrs].take j).flatten ++ ls := by
        rw [List.take_add_one, hls]; simp
      ihave HK : (∃ (k : Nat) (av : GoString) (mp' : GMap GoString Bool),
          "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ av ∗ "Hsm" ∷ sm ↦$ mp' ∗
          "%Hk" ∷ ⌜k ≤ ls.length ∧ seenOk mp' d.memberAddrs
            (([d.storeAddrs, d.compAddrs].take j).flatten ++ ls.take k)⌝ : IProp GF) $$ [i a Hsm]
      · iexists 0, _, _
        iframe
        ipureintro
        exact ⟨by omega, by simpa using Hok⟩
      wp_for HK
      obtain ⟨Hk1, Hok'⟩ := Hk
      by_cases hk : k < ls.length
      · obtain ⟨hc', h0', hsk, hwk⟩ := idx_lt_of _ _ _ Hlsj.1 Hlsj.2 hk
        simp only [decide_eq_true hc', eq_self_iff_true, decide_true, ↓reduceIte]
        (try wp_auto)
        simp only [h0', hc', _root_.and_self, ↓reduceIte]
        obtain ⟨x, hx⟩ : ∃ x, ls[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
        wp_apply (wp_load_slice_index sj (sint.Z (W64 (k : Int))) ls DFrac.discard x h0') $$ [] as -
        · iframe #; ipureintro; rw [hsk]; exact hx
        (try wp_auto)
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl
        wp_if_destruct
        · err_exit
        have hl255 := strlen_le _ 255 Hsl (by decide) Hif
        wp_apply (hAddr x (by omega))
        cases hab : Net.addrOk x
        · simp only [Bool.not_false]
          err_exit
        simp only [Bool.not_true]
        wp_auto
        wp_apply (wp_map_lookup1 _ _ sm _ _) $$ [Hsm] as Hsm
        · iframe
        rw [Hok'.1 x (fun h0 => by rw [h0] at hab; exact absurd hab (by decide))]
        split
        · simp only [Option.getD_some]
          err_exit
        rename_i hin
        simp only [Option.getD_none]
        rw [show (zero_val Bool) = false from rfl]
        wp_auto
        wp_apply wp_mapInsert $$ [Hsm] as Hsm
        · iframe
        have Hok2 := seenOk_insert _ _ _ _ Hok' hin hab (by unfold etcd_dist.typed.maxLen; exact hl255)
        (try wp_auto)
        wp_for_post
        iframe
        iexists (k + 1), _, _
        rw [hwk]
        iframe
        ipureintro
        refine ⟨by omega, ?_⟩
        rw [List.take_add_one, hx]
        simpa [List.append_assoc] using Hok2
      · have hkl : k = ls.length := by omega
        have hc' := idx_ge_of _ _ _ Hlsj.1 Hlsj.2 hkl
        simp only [decide_eq_false hc', false_neq_true, decide_false, decide_true, Bool.false_eq_true,
          ↓reduceIte]
        subst hkl
        rw [List.take_length] at Hok'
        (try wp_auto)
        wp_for_post
        iframe
        iexists (j + 1), _, _
        rw [hw]
        iframe
        ipureintro
        refine ⟨by omega, ?_⟩
        rw [htk]; exact Hok'
    · have hj2 : j = 2 := by omega
      have hc := idx2_end j hj2
      simp only [decide_eq_false hc, false_neq_true, decide_false, decide_true, Bool.false_eq_true,
        ↓reduceIte]
      subst hj2
      (try wp_auto)
      iapply HΦ
      ipureintro
      intro _
      have hfl : (List.take 2 [d.storeAddrs, d.compAddrs]).flatten = d.storeAddrs ++ d.compAddrs := by simp
      rw [hfl] at Hok
      have hwl0 : d.cluster.workloads = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [Hlw.1, hwl]; rfl
      have h1 : sint.Z (W64 1) = 1 := rfl
      refine ⟨hcwf, hau, by rw [hret]; rfl, hwl0, hstore, ⟨hck, by omega⟩,
        len_eq_Z _ _ _ Hls.1 (by rw [hlen1]; exact hsum) (by unfold Workload.StoreOk at hstore; omega),
        by rw [Hlc.1, hlen2]; rfl, fun a ha => ⟨(Hok.2.2 a ha).2, (Hok.2.2 a ha).1⟩, ?_⟩
      have := Hok.2.1
      simpa [List.append_assoc] using this

end proof

end k8s_dist
end EtcdGrove
end Perennial
