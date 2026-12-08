/-
The proof of `Do` (`Net/Spec/.../lib/remote/Do.lean`), over a service `S : DoSvc` (`Do.wp_proof_svc`; `Do.wp_proof`, at the end, is its instance at a store, `RBase.doSvc`). Below, `R.…` of the RBase version reads `S.…`; a decoded output with `S.isUnk o` is returned as unknown with `Fu o`. After `EncIn` (a request longer than
`maxLen` goes to `hang`), `tries` is `T` (1 for a write, `ReadTries` = 3 for a read: the `if` is
closed by `wp_wand_l`, so the rest is one proof). `NewProph` gives the typed prophecies `xs`
(txnlin's `typedProph`) and `ys`; `known` says whether `xs`'s head is some attempt `kt < T`, and the
caller's choice is applied at it and at the bytes `ys` says (`prophBytes ys`): a slot update
`slotUpd R i Φb` and, if `known`, a way from `Φb o` of an output whose bytes are those to `Φo o`
(`Φb` is `True` and `Ψ` returned if not `known`). The loop's invariant: the attempt counter `kv`,
the prophecies unresolved, and the owned update while `kv ≤ kt` (`kt` is 0 if not `known`). Attempt
`kv` carries the owned update if `kv = kt`, and otherwise the read's persistent one (`kv ≠ kt`, both
below `T`, so `T > 1`: a read). An answer that decodes to an output `ov o` resolves `xs` with `kv`:
so `known` and `kv = kt`, and the slot gave `Φb o`; then `ys` with the reply's length and bytes
(the inner loop), so `prophBytes ys` is the reply's bytes, `encOut (ov o)` (`repP`, at the store's fixed-value wire `RBase.svc`), and the choice
gives `Φo o`. An answer of the unknown output resolves `xs` with `T`: so not `known`, and `Ψ` is
returned; the loop's end resolves with `T`, not `known` either.
-/
module

public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Do
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.attempt
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.hang
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Proph

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.mit_pdos.etcd_grove.examples.lib.remote

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable {St I O : Type} [Pos.Countable I] [Pos.Countable O]

/-! The reply's byte loop: its counter `j` stays below the reply's length `L < 2^63`. -/

theorem byteLoop_lt {L : Nat} {j n : w64} (hL : L < 2 ^ 63) (hjL : uint.nat j ≤ L)
    (hn : L = sint.nat n ∧ 0 ≤ sint.Z n) (hif : sint.Z j < sint.Z n) : uint.nat j < L := by
  obtain ⟨rfl, h2⟩ := hn
  word

theorem byteLoop_in {L : Nat} {j n : w64} (hL : L < 2 ^ 63) (hjL : uint.nat j ≤ L)
    (hn : L = sint.nat n ∧ 0 ≤ sint.Z n) (hif : sint.Z j < sint.Z n) :
    0 ≤ sint.Z j ∧ sint.Z j < sint.Z n := by
  obtain ⟨rfl, h2⟩ := hn
  constructor <;> word

theorem byteLoop_toNat {L : Nat} {j n : w64} (hL : L < 2 ^ 63) (hjL : uint.nat j ≤ L)
    (hn : L = sint.nat n ∧ 0 ≤ sint.Z n) : (sint.Z j).toNat = uint.nat j := by
  obtain ⟨rfl, h2⟩ := hn
  word

theorem byteLoop_succ {L : Nat} {j : w64} (hL : L < 2 ^ 63) (hj : uint.nat j < L) :
    uint.nat (j + W64 1) = uint.nat j + 1 := by
  word

theorem byteLoop_end {L : Nat} {j n : w64} (hL : L < 2 ^ 63) (hjL : uint.nat j ≤ L)
    (hn : L = sint.nat n ∧ 0 ≤ sint.Z n) (hif : ¬ sint.Z j < sint.Z n) : uint.nat j = L := by
  obtain ⟨rfl, h2⟩ := hn
  word

theorem byteLoop_len {L : Nat} {n : w64} (hL : L < 2 ^ 63)
    (hn : L = sint.nat n ∧ 0 ≤ sint.Z n) : uint.nat n = L := by
  obtain ⟨rfl, h2⟩ := hn
  word

theorem Do.wp_proof_svc (wp_attempt : attempt.spec (GF := GF) (hG := hG) (I := I) (O := O))
    (wp_hang : hang.spec (GF := GF) (hG := hG))
    (wp_NewProph : github_com.goose_lang.primitive.NewProph.spec (GF := GF) (hG := hG))
    (wp_ResolveU64 : github_com.goose_lang.primitive.ProphId.ResolveU64.spec (GF := GF) (hG := hG)) :
    Do.spec_svc (GF := GF) (hG := hG) (I := I) (O := O) := by
  intro S a x i Φo Ψ Fu cd d
  wp_start as ⟨#Hm, #Ha, #Hcd, #Hx, Hbu, Hrd, Hch⟩
  iunfold doCodecOk at Hcd
  icases Hcd with ⟨#Hw, #HIsRead, #HUnk, #HIsUnkO, #HIsUnkU⟩
  iunfold wireOk at Hw
  icases Hw with ⟨#HEncIn, #HDecIn, #HEncOut, #HDecOut, #HEncUnk, #HDecUnk⟩
  wp_auto
  wp_apply HEncIn $$ %x %i Hx as %req Hreq
  ihave %Hrl := ownSlice_len $$ Hreq
  wp_if_destruct
  · wp_apply wp_hang as HF
    iexfalso
    iexact HF
  have Hlen : (S.encIn i).length ≤ maxLen := by
    have h1 := Hrl.1
    have : sint.nat req.len = uint.nat req.len := by word
    simp only [maxLen]; word
  wp_apply HIsRead $$ %x %i Hx
  obtain ⟨T, hT⟩ : ∃ T : Nat, T = if S.isWrite i = true then 1 else 3 := ⟨_, rfl⟩
  have hT1 : 1 ≤ T ∧ T ≤ 3 := by split at hT <;> omega
  ihave #Hrlin : iprop(□ (⌜1 < T⌝ -∗ S.upd i Fu)) $$ [Hrd]
  · cases hw : S.isWrite i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hrd with #Hrd
      imodintro
      iintro -
      iexact Hrd
    · imodintro
      iintro %h
      exfalso
      simp [hT, hw] at h
  wp_bind (If _ _ _)
  iapply (wp_wand_l (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ tries_ptr ↦ W64 T)))
  isplitr [tries]
  rotate_left
  · cases hw : S.isWrite i
    · wp_auto
      have h3 : T = 3 := by simp [hT, hw]
      subst h3
      iframe tries
      ipureintro; rfl
    · wp_auto
      have h1 : T = 1 := by simp [hT, hw]
      subst h1
      iframe tries
      ipureintro; rfl
  iintro %v ⟨%Hv, tries⟩
  subst Hv
  wp_auto_lc 1
  wp_apply (EtcdGrove.linkv.wp_NewProph_typed (τ := w64) wp_NewProph) as %p %xs Hp
  wp_apply (EtcdGrove.linkv.wp_NewProph_typed (τ := w64) wp_NewProph) as %q %ys Hq
  obtain ⟨known, kt, hkt, hkn, hku⟩ : ∃ (known : Bool) (kt : Nat), kt < T ∧
      (known = true → xs.head? = some (W64 kt)) ∧
      (known = false → ∀ k, k < T → xs.head? ≠ some (W64 k)) := by
    by_cases h : ∃ k, k < T ∧ xs.head? = some (W64 k)
    · obtain ⟨k, hk, hh⟩ := h
      exact ⟨true, k, hk, fun _ => hh, fun h => absurd h (by simp)⟩
    · exact ⟨false, 0, by omega, fun h => absurd h (by simp),
        fun _ k hk hh => h ⟨k, hk, hh⟩⟩
  iapply fupd_wp
  imod Hch $$ %known %(prophBytes ys) Hlc1 with Hk
  imodintro
  ihave ⟨%Φb, HX, HL, %hΦb, Hfin⟩ : iprop(∃ Φb : O → IProp GF, (if known then iprop(True) else Ψ) ∗
      S.upd i Φb ∗ ⌜known = false → Φb = Fu⌝ ∗
      (⌜known = true⌝ -∗ ∀ o, ⌜S.encOut o = prophBytes ys ∧ S.isUnk o = false⌝ -∗ Φb o -∗ £ 1 ={⊤}=∗
        Φo o)) $$ [Hk]
  · cases known
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hk with ⟨HΨ, HL⟩
      iexists Fu
      iframe HΨ HL
      isplitr
      · ipureintro; intro _; rfl
      iintro %h; cases h
    · simp only [↓reduceIte]
      icases Hk with ⟨%Φb, HL, Hf⟩
      iexists Φb
      iframe HL
      isplitr
      · ipureintro; intro h; cases h
      iintro -
      iexact Hf
  ihave Hbu := budUnits_le (Gg := hG.goose_globalGS) a (m := T) (n := readTries)
    (by simp only [readTries]; omega) $$ Hbu
  ihave HI : iprop(∃ kv : w64, "k" ∷ k_ptr ↦ kv ∗ "%Hkv" ∷ ⌜0 ≤ sint.Z kv ∧ sint.Z kv ≤ T⌝ ∗
      "Hbu" ∷ budUnits (Gg := hG.goose_globalGS) a (T - uint.nat kv) ∗
      "HL" ∷ ((⌜uint.nat kv ≤ kt⌝ ∗
        S.upd i Φb) ∨
        ⌜kt < uint.nat kv⌝)) $$ [k HL Hbu]
  · iexists W64 0
    iframe k
    isplit
    · ipureintro; constructor <;> word
    isplitl [Hbu]
    · rw [show T - uint.nat (W64 0) = T by simp]
      iexact Hbu
    ileft
    iframe HL
    ipureintro; word
  irename «in» => Hin
  wp_for HI
  wp_if_destruct
  · -- an attempt: the update it carries
    have hkvT : uint.nat kv < T := by
      have hT' : sint.Z (W64 (T : Int)) = T := by
        have : T = 1 ∨ T = 2 ∨ T = 3 := by omega
        rcases this with h | h | h <;> subst h <;> rfl
      have h0 := Hkv.1
      have : uint.nat kv = (sint.Z kv).toNat := by word
      omega
    ihave ⟨%Φa, HLa, %hΦa, HL⟩ : iprop(∃ Φa : O → IProp GF, S.upd i Φa ∗
        ⌜(known = true → uint.nat kv = kt → Φa = Φb) ∧ (known = false → Φa = Fu)⌝ ∗
        ((⌜uint.nat (kv + W64 1) ≤ kt⌝ ∗
          S.upd i Φb) ∨
          ⌜kt < uint.nat (kv + W64 1)⌝)) $$ [HL]
    · by_cases hk : uint.nat kv = kt
      · icases HL with (⟨-, HL⟩ | %h)
        · iexists _
          iframe HL
          isplit
          · ipureintro; exact ⟨fun _ _ => rfl, hΦb⟩
          iright; ipureintro; word
        · exfalso; omega
      · ihave HLa := Hrlin $$ %(by omega)
        iexists Fu
        iframe HLa
        isplit
        · ipureintro; exact ⟨fun _ h => absurd h hk, fun _ => rfl⟩
        icases HL with (⟨%h, HL⟩ | %h)
        · ileft; iframe HL; ipureintro; word
        · iright; ipureintro; word
    have hkv1 : uint.nat (kv + W64 1) = uint.nat kv + 1 := by
      have : uint.nat kv < 3 := by omega
      word
    rw [show T - uint.nat kv = (T - uint.nat (kv + W64 1)) + 1 by omega]
    rw [budUnits_succ]
    icases Hbu with ⟨Hu, Hbu⟩
    wp_apply wp_attempt S.toRSvc a i Φa req (DFrac.own 1) d Hlen
      $$ [Hreq HLa Hu] as %rep %ok ⟨Hreq, Hres⟩
    · iframe Hm Ha Hreq HLa Hu
    icases Hres with (%Hf | ⟨%Hok, Hv⟩)
    · subst Hf
      wp_auto
      wp_for_post
      iframe
      iexists kv + W64 1
      iframe
      ipureintro; word
    subst Hok
    wp_auto
    icases Hv with (⟨%o, Hrep, HΦa⟩ | ⟨%v, Hrep, %Hu⟩)
    · imod (ownSlice_persist (V := w8) rep (DFrac.own 1) (S.encOut o)) $$ Hrep with #Hrep
      wp_apply HDecOut $$ %o %rep %DFrac.discard [Hrep] as %xd %good Hxd
      · iexact Hrep
      cases good
      · wp_auto
        wp_for_post
        iframe
        iexists kv + W64 1
        iframe
        ipureintro; word
      ihave #Hov := Hxd $$ %rfl
      wp_auto_lc 1
      irename Hlc1 => Hlcf
      wp_apply HIsUnkO $$ %xd %o Hov
      cases hu : S.isUnk o
      case true =>
        -- an output that is an unknown one: returned as unknown
        wp_auto
        wp_apply (EtcdGrove.linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 p_ptr _ p xs _) $$ [p Hp]
          as %xs' ⟨%Hxs, -, -⟩
        · iframe
        cases known
        · have he := hΦa.2 rfl
          subst he
          wp_for_post
          iapply HΦ
          iright
          simp only [Bool.false_eq_true, ↓reduceIte]
          iframe HX
          iright; iright
          iexists o
          iframe Hov HΦa
          ipureintro; exact hu
        · exfalso
          have h := hkn rfl
          rw [Hxs] at h; simp at h
          have : T = kt := by
            have := congrArg BitVec.toNat h
            simp at this
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
            exact this
          omega
      wp_auto
      wp_apply (EtcdGrove.linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 p_ptr _ p xs _) $$ [p Hp]
        as %xs' ⟨%Hxs, -, -⟩
      · iframe
      cases known
      · exfalso
        apply hku rfl (uint.nat kv) hkvT
        rw [Hxs]; simp
      · have hk : uint.nat kv = kt := by
          have h := hkn rfl
          rw [Hxs] at h; simp at h
          subst h; word
        obtain rfl := hΦa.1 rfl hk
        -- the answer's bytes: the second prophecy; the choice's update is eliminated at the end
        iapply wp_fupd
        ihave %Hrl := ownSlice_len $$ Hrep
        wp_apply (EtcdGrove.linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 q_ptr _ q ys _) $$ [q Hq]
          as %ys0 ⟨%Hys, q, Hq⟩
        · iframe
        ihave HJ : (∃ (j : w64) (ysj : List w64), "j" ∷ j_ptr ↦ j ∗ "q" ∷ q_ptr ↦ q ∗
            "Hq" ∷ EtcdGrove.linkv.typedProph w64 q ysj ∗
            "%Hj" ∷ ⌜uint.nat j ≤ (S.encOut o).length ∧
              ys0 = ((S.encOut o).take (uint.nat j)).map (fun b => W64 (uint.Z b)) ++ ysj⌝
            : IProp GF) $$ [j q Hq]
        · iexists W64 0, ys0
          iframe
          ipureintro; simp
        wp_for HJ
        wp_if_destruct
        · have hj : uint.nat j < (S.encOut o).length :=
            byteLoop_lt (S.encOut_len _) Hj.1 Hrl Hif
          obtain ⟨b, hb⟩ : ∃ b, (S.encOut o)[uint.nat j]? = some b :=
            ⟨_, List.getElem?_eq_getElem hj⟩
          have hs : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z rep.len :=
            byteLoop_in (S.encOut_len _) Hj.1 Hrl Hif
          rw [ite_eq_left hs]
          wp_apply wp_load_slice_index rep (sint.Z j) (S.encOut o) DFrac.discard b
            (by word) $$ [Hrep] as -
          · iframe Hrep
            ipureintro
            rw [byteLoop_toNat (S.encOut_len _) Hj.1 Hrl]; exact hb
          wp_apply (EtcdGrove.linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 q_ptr _ q ysj _) $$ [q Hq]
            as %ysj' ⟨%Hysj, q, Hq⟩
          · iframe
          wp_for_post
          iframe
          iexists j + W64 1, ysj'
          iframe
          ipureintro
          have hsucc := byteLoop_succ (S.encOut_len _) hj
          refine ⟨by omega, ?_⟩
          rw [Hj.2, Hysj, hsucc,
            List.take_add_one, hb]
          simp
        · have hjl : uint.nat j = (S.encOut o).length :=
            byteLoop_end (S.encOut_len _) Hj.1 Hrl Hif
          have hbs : prophBytes ys = S.encOut o := by
            rw [Hys, Hj.2, hjl, List.take_of_length_le (Nat.le_refl _)]
            apply prophBytes_eq
            exact byteLoop_len (S.encOut_len _) Hrl
          wp_for_post
          imod Hfin $$ %(by trivial) %o %(And.intro hbs.symm hu) HΦa Hlcf with HΦo
          imodintro
          wp_auto
          iapply HΦ
          ileft
          iexists o
          iframe HΦo Hov
          ipureintro; exact hu
    · imod (ownSlice_persist (V := w8) rep (DFrac.own 1) (S.encUnk v)) $$ Hrep with #Hrep
      wp_apply HDecUnk $$ %i %v %rep %DFrac.discard %Hu [Hrep] as %xd %good Hxd
      · iexact Hrep
      cases good
      · wp_auto
        wp_for_post
        iframe
        iexists kv + W64 1
        iframe
        ipureintro; word
      ihave #Hxr := Hxd $$ %rfl
      wp_auto
      wp_apply HIsUnkU $$ %i %xd [Hxr]
      · iright; iexact Hxr
      wp_apply (EtcdGrove.linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 p_ptr _ p xs _) $$ [p Hp]
        as %xs' ⟨%Hxs, -, -⟩
      · iframe
      cases known
      · wp_for_post
        iapply HΦ
        iright
        simp only [Bool.false_eq_true, ↓reduceIte]
        iframe HX
        iright; ileft
        iexact Hxr
      · exfalso
        have h := hkn rfl
        rw [Hxs] at h; simp at h
        have : T = kt := by
          have := congrArg BitVec.toNat h
          simp at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          exact this
        omega
  · -- no attempt answered
    wp_apply (EtcdGrove.linkv.wp_ptr_ResolveU64_typed wp_ResolveU64 p_ptr _ p xs _) $$ [p Hp]
      as %xs' ⟨%Hxs, -, -⟩
    · iframe
    cases known
    · wp_apply HUnk $$ %x %i Hx as %v %Hv
      iapply HΦ
      iright
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe HX
      ileft
      ipureintro; exact Hv
    · exfalso
      have h := hkn rfl
      rw [Hxs] at h; simp at h
      have : T = kt := by
        have := congrArg BitVec.toNat h
        simp at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact this
      omega

/-- **`Do.spec`, the instance at a store's service** (`RBase.doSvc`, `Fu` trivial): a read's persistent
`lin` is its slot update, and so is a write's `lin`; no output is an unknown one. -/
theorem Do.wp_proof (wp_attempt : attempt.spec (GF := GF) (hG := hG) (I := I) (O := O))
    (wp_hang : hang.spec (GF := GF) (hG := hG))
    (wp_NewProph : github_com.goose_lang.primitive.NewProph.spec (GF := GF) (hG := hG))
    (wp_ResolveU64 : github_com.goose_lang.primitive.ProphId.ResolveU64.spec (GF := GF) (hG := hG)) :
    Do.spec (GF := GF) (hG := hG) (St := St) (I := I) (O := O) := by
  intro J R a x i Φo Ψ cd d
  have H := Do.wp_proof_svc (GF := GF) (hG := hG) (I := I) (O := O) wp_attempt wp_hang wp_NewProph
    wp_ResolveU64
  iintro %Φ ⟨#Hinit, #Hm, #Ha, #Hcd, #Hx, Hbu, Hrd, Hch⟩ HΦ
  ihave #Hdc := codecOk_doCodecOk R cd $$ Hcd
  ihave #Hrd' : iprop(□ (⌜R.B.isWrite (R.mi i) = false⌝ -∗ slotUpd (Gg := hG.goose_globalGS) R i
      (fun _ => iprop(True)))) $$ [Hrd]
  · cases hw : R.B.isWrite (R.mi i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hrd with #Hrd
      imodintro
      iintro -
      rw [slotUpd_read R hw]
      imodintro
      iexact Hrd
    · imodintro
      iintro %h; cases h
  wp_apply (H (RBase.doSvc (Gg := hG.goose_globalGS) R) a x i Φo Ψ (fun _ => iprop(True)) cd d)
    $$ [Hbu Hch] as %v Hv
  · iframe Hm Ha Hdc Hbu
    isplitr
    · iexact Hx
    isplitr
    · cases hw : R.B.isWrite (R.mi i)
      · simp only [RBase.doSvc, hw, Bool.false_eq_true, ↓reduceIte]
        ihave HL := Hrd' $$ %trivial
        imodintro
        iexact HL
      · simp only [RBase.doSvc, hw, ↓reduceIte]
        ipureintro; trivial
    iintro %known %bs -
    imod Hch $$ %known %bs with Hk
    imodintro
    cases known
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hk with ⟨HΨ, HL⟩
      iframe HΨ
      cases hw : R.B.isWrite (R.mi i)
      · iapply Hrd' $$ %rfl
      · rw [slotUpd_write R hw]
        iexact HL
    · simp only [↓reduceIte]
      icases Hk with ⟨%Φb, HL, Hf⟩
      iexists Φb
      iframe HL
      iintro %o ⟨%he, -⟩ HΦb Hlc
      iapply Hf $$ %o %he HΦb Hlc
  iapply HΦ
  icases Hv with (⟨%o, #he, -, HΦo⟩ | ⟨HΨ, (%he | #he | ⟨%o, -, %hu, -⟩)⟩)
  · ileft
    iexists o
    iframe HΦo
    iexact he
  · iright
    iframe HΨ
    have he' : v = R.unk i := he
    subst he'
    iapply (R.unkRcv_unk i)
  · iright
    iframe HΨ
    iexact he
  · cases hu

end proof

end github_com.mit_pdos.etcd_grove.examples.lib.remote
end Perennial
