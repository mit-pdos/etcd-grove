/- Lean-first (no Rocq counterpart).

# The tail's access across a resize window (I3b; `notes/wal-fsext-plan.md`, I3b log, `wal-tc2`)

`walInvBody_tailW`: `walInvBody_tail` (`TailAcc.lean`) whose continuation takes the new invariant's
pure parts (`WalsOk` of the new layout, and `DirKeysOk` carried) from the caller instead of deriving
them from an exact tail of unchanged length: a resize changes the tail's length (a truncate's landing)
and opens a window on it (`SegExact` fails until the fdatasync after it), where `walsOk_tail`'s
hypotheses do not hold. The crash condition of the window layout (`CrashOk`, inside `WalsOk`) is the
caller's to prove (the open item of the I3b log).

`walParked_tailW`: `walParked_tail` without its length premise (the tail is out of the parked state, so
its parked part is `emp` either way).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailAcc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
  [W : WalGS GF]
variable {tt : TornTag → GoString → Prop}

/-- **The parked halves with a tail replaced** by one of the same inode (any length), the changes in
flight changed on the tail only, which is out. -/
theorem walParked_tailW (Ls : GMap GoString WalLay) (cl : List Claim) (F F' : GMap Ino SegFl)
    (dir : GoString) (lay : WalLay)
    (pre : List SegG) (g0 g : SegG) (wr' : Nat) (hl : Ls !! dir = some lay)
    (hs : lay.segs = pre ++ [g0]) (hino : g.ino = g0.ino)
    (hF : ∀ i, i ≠ g0.ino → F' !! i = F !! i) :
    walParkedIn (L := L) (W := W) Ls cl F g0.ino ⊢
      walParked (L := L) (W := W) (<[dir := tailLay lay pre g wr']> Ls) cl F' := by
  unfold walParkedIn walParked
  iintro ⟨%b, %o, Ha, Hoa, %hp, Hs, Hc, Ht, Hw⟩
  iexists b, o
  iframe Ha Hoa
  isplitr
  · ipureintro
    intro i hi
    by_cases he : i = g0.ino
    · rw [he]; exact hp.2
    · rw [hF i he] at hi; exact hp.1 i hi
  isplitl [Hs]
  · iapply segsAll_sep_tail (fun x => iprop(if x.ino ∈ o.O then emp else segResP (L := L) x)) Ls dir
      lay pre g0 g wr' hl hs ?_ $$ Hs
    rw [hino]
    simp only [if_pos hp.2]
    exact .rfl
  isplitl [Hc]
  · iapply BigSepL.bigSepL_mono (fun {k c} _ => ?_) $$ Hc
    have e : ParkedClaim (<[dir := tailLay lay pre g wr']> Ls) o.D c ↔ ParkedClaim Ls o.D c := by
      unfold ParkedClaim; rw [walDirClaimOf_tail hl c]
    simp only [propext e]
    exact .rfl
  isplitl [Ht]
  · iapply walTmpParked_insert Ls o.T dir lay (tailLay lay pre g wr') hl rfl $$ Ht
  · iapply walOthersL_mono (fun c _ hc => ⟨(walDirClaimOf_tail hl c).1 hc, rfl⟩) $$ Hw

/-- **The right to step a tail**: its key (`ok = none`), or the token of the tail lent to the
invariant with its `old` `k` long, of kind `p` (`ok = some (k, p, t)`; `walLentTokT`, with the layout's target `t` (TORN), I3b, `wal-tc14`;
`p = true`: registered, not yet zeroed, `wal-tc15`). -/
def walTailKeyL (dir : GoString) (γ : GName) : Option (Nat × Bool × List WalEnc.WalRec) → IProp GF
  | none => walTailKey (W := W) dir γ
  | some (k, p, t) => walLentTokT (W := W) dir γ k p t

theorem walTailKeyL_none (dir : GoString) (γ : GName) :
    walTailKeyL (W := W) dir γ none = walTailKey (W := W) dir γ := rfl

theorem walTailKeyL_some (dir : GoString) (γ : GName) (k : Nat) (p : Bool) (t : List WalEnc.WalRec) :
    walTailKeyL (W := W) dir γ (some (k, p, t)) = walLentTokT (W := W) dir γ k p t := rfl

instance walTailKeyL_timeless (dir : GoString) (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) :
    Timeless (walTailKeyL (W := W) dir γ ok) := by
  rcases ok with _ | ⟨k, p, t⟩
  · rw [walTailKeyL_none]; unfold walTailKey; letI := walAllG (W := W); infer_instance
  · rw [walTailKeyL_some]; infer_instance

/-- **The tail registered at its record's name**, and, if lent, its `old` as long as lent; F-Z unless
it is registered, not yet zeroed (then `TailZ0`, `walTailsRes`'s fact; I3b, `wal-tc15`). -/
theorem walTailKeyL_lookup (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) :
    ⊢ walTailsAuth (W := W) T -∗ walLentRes (W := W) T Ls tt -∗ walTailKeyL (W := W) dir γ ok -∗
      ⌜T !! dir = some γ ∧ (∀ k p t, ok = some (k, p, t) → LentOk T Ls dir (γ, k, p, false, [])) ∧
        ∀ lay, Ls !! dir = some lay → TailZ0 lay → TailZK ok lay⌝ ∗ walTailsAuth (W := W) T ∗
        walLentRes (W := W) T Ls tt ∗ walTailKeyL (W := W) dir γ ok := by
  rcases ok with _ | ⟨k, p, t⟩
  · rw [walTailKeyL_none]
    iintro Ha HL Hk
    icases walTailKey_lookup T dir γ $$ Ha Hk with %HT
    icases walLentRes_zeros T Ls dir γ $$ Hk HL with ⟨%HZ, Hk, HL⟩
    iframe Ha HL Hk
    ipureintro
    exact ⟨HT, (fun _ _ _ h => nomatch h), fun lay hl _ => HZ lay (by rw [HT]; simp) hl⟩
  · rw [walTailKeyL_some]
    iintro Ha HL Hk
    icases walLentRes_lookupT T Ls dir γ k p t $$ Hk HL with ⟨%hx, Hk, HL⟩
    iframe Ha HL Hk
    ipureintro
    refine ⟨hx.1.1, fun k' p' t' h => by cases h; exact hx.1, fun lay hl hz => ?_⟩
    cases p
    · exact hx.2.2 rfl lay hl
    · obtain ⟨-, la, hla, -, hkr⟩ := hx.1
      rw [hl] at hla; cases hla
      exact ⟨hz, hkr rfl⟩

/-- **The right to step a tail, with the torn bit of a kind-`true` token** (W1 Type bytes, design §34.2
item 1): `Repair`'s truncate holds the raw token (`walLentTokBB … true bt`), whose bit says whether the
directory may be torn; every other holder `walTailKeyL` (`walTailKeyLB_of_ne`). -/
def walTailKeyLB (dir : GoString) (γ : GName) : Option (Nat × Bool × List WalEnc.WalRec) → Bool → IProp GF
  | some (k, true, t), bt => walLentTokBT (W := W) dir γ k true bt t
  | ok, _ => walTailKeyL (W := W) dir γ ok

theorem walTailKeyLB_of_ne (dir : GoString) (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) (bt : Bool)
    (h : ∀ k t, ok ≠ some (k, true, t)) :
    walTailKeyLB (W := W) dir γ ok bt = walTailKeyL (W := W) dir γ ok := by
  rcases ok with _ | ⟨k, _ | _, t⟩
  · rfl
  · rfl
  · exact absurd rfl (h k t)

theorem walTailKeyLB_none (dir : GoString) (γ : GName) (bt : Bool) :
    walTailKeyLB (W := W) dir γ none bt = walTailKey (W := W) dir γ := rfl

theorem walTailKeyLB_false (dir : GoString) (γ : GName) (k : Nat) (t : List WalEnc.WalRec) (bt : Bool) :
    walTailKeyLB (W := W) dir γ (some (k, false, t)) bt = walLentTokT (W := W) dir γ k false t := rfl

theorem walTailKeyLB_true (dir : GoString) (γ : GName) (k : Nat) (t : List WalEnc.WalRec) (bt : Bool) :
    walTailKeyLB (W := W) dir γ (some (k, true, t)) bt = walLentTokBT (W := W) dir γ k true bt t := rfl

theorem walTailKeyL_toLB (dir : GoString) (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) (bt : Bool)
    (h : ∀ k t, ok ≠ some (k, true, t)) :
    walTailKeyL (W := W) dir γ ok ⊢ walTailKeyLB (W := W) dir γ ok bt := by
  rw [walTailKeyLB_of_ne _ _ _ _ h]

theorem walTailKeyLB_toL (dir : GoString) (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) (bt : Bool)
    (h : ∀ k t, ok ≠ some (k, true, t)) :
    walTailKeyLB (W := W) dir γ ok bt ⊢ walTailKeyL (W := W) dir γ ok := by
  rw [walTailKeyLB_of_ne _ _ _ _ h]

instance walTailKeyLB_timeless (dir : GoString) (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) (bt : Bool) :
    Timeless (walTailKeyLB (W := W) dir γ ok bt) := by
  rcases ok with _ | ⟨k, _ | _, t⟩
  · rw [walTailKeyLB_of_ne _ _ _ _ (fun _ _ h => by cases h)]; infer_instance
  · rw [walTailKeyLB_of_ne _ _ _ _ (fun _ _ h => by cases h)]; infer_instance
  · rw [walTailKeyLB_true]; infer_instance

/-- `walTailKeyL_lookup` by `walTailKeyLB`. -/
theorem walTailKeyLB_lookup (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) (bt : Bool) :
    ⊢ walTailsAuth (W := W) T -∗ walLentRes (W := W) T Ls tt -∗ walTailKeyLB (W := W) dir γ ok bt -∗
      ⌜T !! dir = some γ ∧ (∀ k p t, ok = some (k, p, t) → LentOk T Ls dir (γ, k, p, false, [])) ∧
        ∀ lay, Ls !! dir = some lay → TailZ0 lay → TailZK ok lay⌝ ∗ walTailsAuth (W := W) T ∗
        walLentRes (W := W) T Ls tt ∗ walTailKeyLB (W := W) dir γ ok bt := by
  by_cases hne : ∀ k t, ok ≠ some (k, true, t)
  · rw [walTailKeyLB_of_ne _ _ _ _ hne]; exact walTailKeyL_lookup T Ls dir γ ok
  · obtain ⟨k, t, e⟩ : ∃ k t, ok = some (k, true, t) :=
      Classical.byContradiction fun hc => hne (fun k t h => hc ⟨k, t, h⟩)
    subst e
    rw [walTailKeyLB_true]
    iintro Ha HL Hk
    icases walLentRes_lookupBT T Ls dir γ k true bt t $$ Hk HL with ⟨%hx, Hk, HL⟩
    iframe Ha HL Hk
    ipureintro
    refine ⟨hx.1.1, fun k' p' t' h => by cases h; exact hx.1, fun lay hl hz => ?_⟩
    obtain ⟨-, la, hla, -, hkr⟩ := hx.1
    rw [hl] at hla; cases hla
    exact ⟨hz, hkr rfl⟩

/-- **The torn directories' predicate at the stepped tail** (design §34.2 item 2): `dir` stays in it only
when its token is of kind `true` with the bit set. -/
theorem walTailKeyLB_tt (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) (bt : Bool) (hT : T !! dir ≠ none) :
    ⊢ walTailKeyLB (W := W) dir γ ok bt -∗ walLentRes (W := W) T Ls tt -∗
      walTailKeyLB (W := W) dir γ ok bt ∗
        walLentRes (W := W) T Ls (tcIf (fun d => d ≠ dir ∨ ((∃ k t, ok = some (k, true, t)) ∧ bt = true)) tt) := by
  rcases ok with _ | ⟨k, _ | _, t⟩
  · rw [walTailKeyLB_of_ne _ _ _ _ (fun _ _ h => by cases h), walTailKeyL_none]
    exact walLentRes_tt_key dir γ hT _ (fun k hk d e h => (tcIf_bad hk).2 ⟨Or.inl e, h⟩)
  · rw [walTailKeyLB_of_ne _ _ _ _ (fun _ _ h => by cases h), walTailKeyL_some]
    exact walLentRes_tt_lentT dir γ k t hT _ (fun k hk d e h => (tcIf_bad hk).2 ⟨Or.inl e, h⟩)
  · rw [walTailKeyLB_true]
    exact walLentRes_tt_lentB dir γ k bt t hT _ (fun k hk d e h => (tcIf_bad hk).2 ⟨Or.inl e, h⟩)
      (fun hb k' hk h => (tcIf_bad hk).2 ⟨Or.inr ⟨⟨k, t, rfl⟩, hb⟩, h⟩)

/-- **The lent registry under a replacement of the tail's layout, by the tail's right** (the W7-W12 log,
thirteenth session): `walLentRes_insert_same` (by the key: F-Z kept; registered, not yet zeroed: F-Z or
`RepOld` of the new layout) or `walLentRes_insert_sameL` (lent, kind `false`), as a wand for the layout
chosen later. -/
theorem walTailKeyL_same (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) (lay : WalLay) (hl : Ls !! dir = some lay)
    (hZ : TailZK ok lay) :
    ⊢ walTailKeyL (W := W) dir γ ok -∗ walLentRes (W := W) T Ls tt -∗
      walTailKeyL (W := W) dir γ ok ∗
        ∀ lay' : WalLay, ⌜lay'.old.length = lay.old.length ∧ (TailZeros lay → TailZeros lay') ∧
          (TailPend lay → TailZeros lay' ∨ TailPend lay') ∧ (T !! dir = none → TailZ0 lay → TailZ0 lay') ∧
          TailRK ok lay' ∧ lay'.tgt = lay.tgt ∧ lay'.pre = lay.pre⌝ -∗
          walLentRes (W := W) T (<[dir := lay']> Ls) tt := by
  rcases ok with _ | ⟨k, _ | _, t⟩
  · iintro Hk HL
    iframe Hk
    iintro %lay' %h
    obtain ⟨ho, hz, hp, hz0, -, ht, hpre⟩ := h
    iapply walLentRes_insert_same (W := W) T Ls dir lay lay' hl ho hz (fun _ => hp) hz0
      (fun _ _ => Or.inl (hz hZ)) ht hpre $$ HL
  · rw [walTailKeyL_some]
    iintro Hk HL
    icases walLentRes_insert_sameL (W := W) T Ls dir γ k t lay hl $$ Hk HL with ⟨Hk, HLw⟩
    iframe Hk
    iintro %lay' %h
    obtain ⟨ho, hz, hp, hz0, -, ht, hpre⟩ := h
    iapply HLw
    ipureintro; exact ⟨ho, hz, hp, hz0, ht, hpre⟩
  · iintro Hk HL
    iframe Hk
    iintro %lay' %h
    obtain ⟨ho, hz, hp, hz0, hr, ht, hpre⟩ := h
    iapply walLentRes_insert_same (W := W) T Ls dir lay lay' hl ho hz (fun _ => hp) hz0
      (fun _ _ => hr) ht hpre $$ HL

/-- `walTailKeyL_same` by `walTailKeyLB`. -/
theorem walTailKeyLB_same (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) (bt : Bool) (lay : WalLay) (hl : Ls !! dir = some lay)
    (hZ : TailZK ok lay) :
    ⊢ walTailKeyLB (W := W) dir γ ok bt -∗ walLentRes (W := W) T Ls tt -∗
      walTailKeyLB (W := W) dir γ ok bt ∗
        ∀ lay' : WalLay, ⌜lay'.old.length = lay.old.length ∧ (TailZeros lay → TailZeros lay') ∧
          (TailPend lay → TailZeros lay' ∨ TailPend lay') ∧ (T !! dir = none → TailZ0 lay → TailZ0 lay') ∧
          TailRK ok lay' ∧ lay'.tgt = lay.tgt ∧ lay'.pre = lay.pre⌝ -∗
          walLentRes (W := W) T (<[dir := lay']> Ls) tt := by
  by_cases hne : ∀ k t, ok ≠ some (k, true, t)
  · rw [walTailKeyLB_of_ne _ _ _ _ hne]; exact walTailKeyL_same T Ls dir γ ok lay hl hZ
  · obtain ⟨k, t, e⟩ : ∃ k t, ok = some (k, true, t) :=
      Classical.byContradiction fun hc => hne (fun k t h => hc ⟨k, t, h⟩)
    subst e
    iintro Hk HL
    iframe Hk
    iintro %lay' %h
    obtain ⟨ho, hz, hp, hz0, hr, ht, hpre⟩ := h
    iapply walLentRes_insert_same (W := W) T Ls dir lay lay' hl ho hz (fun _ => hp) hz0
      (fun _ _ => hr) ht hpre $$ HL

/-- **The tail's access, the new invariant's pure parts given** (see the file header), by the tail's
key or, the tail lent, its token (`walTailKeyL`, which also gives `old`'s length). -/
theorem walInvBody_tailW (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino)
    (r : GoString) (s : AbsDiskState) (dir : GoString) (γ : GName) (ok : Option (Nat × Bool × List WalEnc.WalRec)) (bt : Bool)
    (tg : TailG) (m : OsMeta) :
    ⊢ walInvBody (L := L) (W := W) C Mr R jr r s -∗ walTailKeyLB (W := W) dir γ ok bt -∗
      tailVar (W := W) γ tg -∗ tailHeld (L := L) tg m -∗
      ∃ (Ls : GMap GoString WalLay) (cl : List Claim) (n : Nat) (F : GMap Ino SegFl) (d : WalDur)
        (lay : WalLay) (pre : List SegG) (g0 : SegG),
        ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs = pre ++ [g0] ∧
          tg = tailG d lay g0.ino (F !! g0.ino) ∧ WalsOk C Mr R jr s Ls cl n ∧
          (∃ ents, WalAbsD C Mr d lay ents) ∧ g0.om.cut = none ∧ TailZK ok lay ∧
          TailBound C Mr d lay ∧ (∀ k p t, ok = some (k, p, t) → lay.old.length = k)⌝ ∗
        segResF (L := L) F g0 ∗ walTailKeyLB (W := W) dir γ ok bt ∗ tailVar (W := W) γ tg ∗
        tailVar (W := W) γ tg ∗ tailHeld (L := L) tg m ∗
        (∀ (g : SegG) (wr' : Nat) (F' : GMap Ino SegFl),
          ⌜g.ino = g0.ino ∧ g.name = g0.name ∧ (∀ i, i ≠ g0.ino → F' !! i = F !! i) ∧
            (wr' = lay.wr ∨ TailZeros lay) ∧
            WalsOk C Mr R jr s (<[dir := tailLay lay pre g wr']> Ls) cl n ∧
            (∀ K c, DirKeysOk C Mr jr s Ls cl n K c →
              DirKeysOk C Mr jr s (<[dir := tailLay lay pre g wr']> Ls) cl n K c) ∧
            TailRK ok (tailLay lay pre g wr') ∧
            (∀ k t, ok = some (k, true, t) → bt = true → TailTorn C Mr d lay → TornHandle C Mr d lay →
              TornHandle C Mr d (tailLay lay pre g wr')) ∧
            (∀ k t, ok = some (k, true, t) → bt = true → TailHard C Mr d lay → ¬ TailTorn C Mr d lay →
              HardHandle C Mr d lay → HardHandle C Mr d (tailLay lay pre g wr'))⌝ -∗
          segResF (L := L) F' g -∗
          tailVar (W := W) γ (tailG d (tailLay lay pre g wr') g.ino (F' !! g.ino)) -∗
          walInvBody (L := L) (W := W) C Mr R jr r s) := by
  letI := walAllG (W := W)
  unfold tailVar
  iintro Hb Hk Hv Hh
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, %Har, Hcl, Hn, Hlays, %HW, %HWC, HCR, Htl, %Hab, %HNm, Hpk,
    ⟨%K, %cp, Hdk, Hcp, %Hdko⟩, %HAt, Hnms, %Hbd⟩
  unfold walTailsRes
  icases Htl with ⟨%T, HTa, %HTo, %HTi, HTm, HL⟩
  icases walTailKeyLB_lookup T Ls dir γ ok bt $$ HTa HL Hk with ⟨%HTk, HTa, HL, Hk⟩
  obtain ⟨HT, hlent, hZK⟩ := HTk
  icases walTailKeyLB_tt T Ls dir γ ok bt (by rw [HT]; simp) $$ Hk HL with ⟨Hk, HL⟩
  ihave ⟨Hent, HTm⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (γ : GName) =>
    iprop(∃ (d : WalDur) (lay : WalLay) (g : SegG),
      ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs.getLast? = some g ∧ TailZ0 lay ∧
        TailBound C Mr d lay⌝ ∗
      ghostVar γ (1 : Qp).half (tailG d lay g.ino (F !! g.ino)))) HT).1 $$ HTm
  icases Hent with ⟨%d, %lay, %g0, %hp, Hv'⟩
  obtain ⟨hd, hl, hg, hZ0, hB⟩ := hp
  have hZ : TailZK ok lay := hZK lay hl hZ0
  icases walTailKeyLB_same T Ls dir γ ok bt lay hl hZ $$ Hk HL with ⟨Hk, HLw⟩
  obtain ⟨pre, hs⟩ := List.getLast?_eq_some_iff.1 hg
  icases ghostVar_agree _ _ _ _ _ $$ Hv Hv' with %Htg
  have HW0 := HW
  obtain ⟨hW1, hW2, hW3, hW4, hW5, hW6⟩ := HW
  obtain ⟨lay1, nm, hj, hl1, hA, hjr, hnm, hc, habs, hcr⟩ := hW1 dir d hd
  rw [hl] at hl1; cases hl1
  have hnd := (segsAll_nodup_iff Ls).1 hW3
  have hg0m : g0 ∈ lay.segs := by rw [hs]; simp
  have hcut0 : g0.om.cut = none := hW4 g0 (mem_segsAll hl hg0m)
  icases (laysResF_del (L := L) F Ls dir lay hl).1 $$ Hlays with ⟨Hsegs, Hrest⟩
  rw [hs]
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hsegs with ⟨Hpre, Hlast⟩
  icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).1 $$ Hlast with Hlast
  -- the tail is out of the parked state (gap B)
  icases walParkedIn_tail (L := L) Ls cl F g0 (mem_segsAll hl hg0m) tg m
    (by rw [Htg]; exact ⟨rfl, rfl⟩) $$ [Hpk Hlast Hh] with ⟨Hpk, Hlast, Hh⟩
  · iframe Hpk Hlast Hh
  iexists Ls, cl, n, F, d, lay, pre, g0
  isplitr
  · ipureintro
    refine ⟨hd, hl, hs, Htg, HW0, ⟨_, habs⟩, hcut0, hZ, hB, fun k p t hk => ?_⟩
    obtain ⟨-, la, hla, hlen⟩ := hlent k p t hk
    rw [hl] at hla; cases hla; exact hlen.1
  iframe Hh
  rw [Htg]
  iframe Hlast Hk Hv Hv'
  iintro %g %wr' %F' %hp Hseg Hvn
  obtain ⟨hino, hname, hF', hwr', hW', hDK', hR', hTH, hHH⟩ := hp
  -- the other segments' parts, unchanged
  have hpre_ne : ∀ g' ∈ pre, g'.ino ≠ g0.ino := by
    intro g' hg' he
    have h := segsAll_nodup_segs hW3 hl
    rw [hs, List.map_append, List.nodup_append] at h
    exact h.2.2 g'.ino (List.mem_map_of_mem hg') g0.ino (by simp) he
  have hrest_ne : ∀ g' ∈ segsAll (<[dir := { lay with segs := [] }]> Ls), g'.ino ≠ g0.ino := by
    intro g' hg' he
    obtain ⟨dir', lay', hl', hg''⟩ := segsAll_mem hg'
    by_cases hne : dir' = dir
    · subst hne
      rw [GMap.lookup_insert] at hl'; cases hl'
      simp only [List.append_nil] at hg''
      have h := hnd.1 dir' lay hl
      rw [List.map_append, List.nodup_append] at h
      exact h.2.2 g'.ino (List.mem_map_of_mem hg'') g0.ino (List.mem_map_of_mem hg0m) he
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hne)] at hl'
      exact hnd.2 dir' dir lay' lay hne hl' hl g' hg'' g0 (List.mem_append_right _ hg0m) he
  ihave Hrest := laysResF_congr (L := L) F F' _ (fun g' hg' => hF' _ (hrest_ne g' hg')) $$ Hrest
  ihave Hpre : [∗list] g' ∈ pre, segResF (L := L) F' g' $$ [Hpre]
  · iapply BigSepL.bigSepL_mono (fun {k g'} hk => ?_) $$ Hpre
    have e := hF' _ (hpre_ne g' (List.mem_of_getElem? hk))
    unfold segResF; rw [e]
  iexists (<[dir := tailLay lay pre g wr']> Ls), cl, n, F'
  iframe Hg Hcl Hn HCR
  isplitr
  · ipureintro; exact Har
  isplitl [Hpre Hseg Hrest]
  · iapply laysResF_put (L := L) F' Ls dir lay (tailLay lay pre g wr') rfl
    iframe Hrest
    simp only [tailLay]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
    iframe Hpre
    iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
    iexact Hseg
  isplitr
  · ipureintro; exact hW'
  isplitr
  · ipureintro; exact HWC
  isplitl [HTa HTm Hvn HLw]
  · iexists T
    ihave HL : walLentRes (W := W) T (<[dir := tailLay lay pre g wr']> Ls)
        (tcIf (fun d => d ≠ dir ∨ ((∃ k t, ok = some (k, true, t)) ∧ bt = true)) (tornClean C Mr s Ls)) $$ [HLw]
    · iapply HLw
      ipureintro
      exact ⟨rfl, id,
        (fun _ => match ok, hZ, hR' with
          | none, hZ, _ => Or.inl hZ
          | some (_, false, _), _, hR' => hR'
          | some (_, true, _), _, hR' => hR'),
        (fun h => absurd h (by rw [HT]; simp)), hR', rfl, rfl⟩
    ihave HL := walLentRes_tt (W := W) (tornClean C Mr s (<[dir := tailLay lay pre g wr']> Ls))
      (fun kk hkk d' h0 => by
        rw [tcIf_bad hkk] at h0
        obtain ⟨hor, ht⟩ := h0
        by_cases e : d' = dir
        · subst e
          obtain ⟨⟨k, t, hk⟩, hb⟩ := hor.resolve_left (fun h => h rfl)
          cases kk
          · obtain ⟨x, la, h1, h2, h3, h4⟩ := ht
            rw [hl] at h2; cases h2
            rw [hd] at h1; cases h1
            exact ⟨d, tailLay lay pre g wr', hd, GMap.lookup_insert _ _ _, h3.congr_lay rfl rfl rfl,
              hTH k t hk hb h3 h4⟩
          · obtain ⟨x, la, h1, h2, h3, h4, h5⟩ := ht
            rw [hl] at h2; cases h2
            rw [hd] at h1; cases h1
            exact ⟨d, tailLay lay pre g wr', hd, GMap.lookup_insert _ _ _, h3.congr_lay rfl rfl rfl,
              fun h' => h4 (h'.congr_lay rfl rfl rfl), hHH k t hk hb h3 h4 h5⟩
          · exact absurd rfl hkk
        · exact tornClean_of_eq rfl (GMap.lookup_insert_ne _ _ (Ne.symm e)) kk ht) (cleanZ_lay (lay' := tailLay lay pre g wr') hl rfl rfl) $$ HL
    iframe HTa HL
    isplitr
    · ipureintro
      exact HTo.insert HT hl hg (by simp [tailLay]) (fun i hi =>
        if e : i = g0.ino then Or.inl (e.trans hino.symm) else Or.inr ⟨by rwa [hF' i e] at hi, e⟩)
    isplitr
    · ipureintro
      exact HTi.of_reg dir (fun h => by rw [HT] at h; cases h) (fun _ _ => rfl)
        (fun k hk => GMap.lookup_insert_ne _ _ (Ne.symm hk))
    iapply (BigSepM.bigSepM_delete (Φ := fun (k : GoString) (γ' : GName) =>
      iprop(∃ (d' : WalDur) (la : WalLay) (g' : SegG),
        ⌜s.wal !! k = some d' ∧ (<[dir := tailLay lay pre g wr']> Ls) !! k = some la ∧
          la.segs.getLast? = some g' ∧ TailZ0 la ∧ TailBound C Mr d' la⌝ ∗
        ghostVar γ' (1 : Qp).half (tailG d' la g'.ino (F' !! g'.ino)))) HT).2
    isplitl [Hvn]
    · iexists d, (tailLay lay pre g wr'), g
      iframe Hvn
      ipureintro
      refine ⟨hd, GMap.lookup_insert _ _ _, by simp [tailLay], ?_, hB⟩
      rcases hwr' with e | hz
      · rcases hZ0 with hz | hz
        · exact Or.inl hz
        · exact Or.inr (by simp only [tailLay]; rw [e]; exact hz)
      · exact Or.inl hz
    · iapply BigSepM.bigSepM_mono (fun {k γ'} hk => ?_) $$ HTm
      have hne : k ≠ dir := by
        change GMap.delete dir T !! k = some γ' at hk
        rintro rfl; rw [GMap.lookup_delete_eq] at hk; cases hk
      iintro ⟨%d', %lay', %g', %hp', Hv''⟩
      obtain ⟨hd', hl', hg', hZ', hB'⟩ := hp'
      have hg'm : g' ∈ lay'.segs := List.mem_of_getLast? hg'
      have he : F' !! g'.ino = F !! g'.ino :=
        hF' _ (hnd.2 k dir lay' lay hne hl' hl g' (List.mem_append_right _ hg'm) g0
          (List.mem_append_right _ hg0m))
      iexists d', lay', g'
      rw [he]
      iframe Hv''
      ipureintro
      exact ⟨hd', by rw [GMap.lookup_insert_ne _ _ (Ne.symm hne)]; exact hl', hg', hZ', hB'⟩
  isplitr
  · ipureintro; exact Hab
  isplitr
  · ipureintro; exact walsNamed_tail hl hs hname hino HNm
  isplitl [Hpk]
  · iapply walParked_tailW Ls cl F F' dir lay pre g0 g wr' hl hs hino hF' $$ Hpk
  isplitl [Hdk Hcp]
  · iexists K, cp
    iframe Hdk Hcp
    ipureintro
    exact hDK' K cp Hdko
  isplitr
  · ipureintro
    exact walsAt_insert hl rfl rfl HAt
  isplitl [Hnms]
  · iapply walNamesRes_insert _ _ _ _ _ _ (tailLay lay pre g wr') hl rfl rfl $$ Hnms
  ipureintro; exact Hbd

end iris

end WalFs
end EtcdGrove
end Perennial

end
