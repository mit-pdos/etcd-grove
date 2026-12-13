-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/Protocol/BootFix.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Lean-first (no Rocq counterpart). keepfix (c) law 3 (2026-11-27, ported 2026-12-10 to the approved
text, coordinator-E #84 7582078361/7582099257): the ghost lemmas of raft's boot law
(`raftBootFix.law`, `raftBootFixC.law`, `Spec/go_etcd_io/raft/v3/RaftBootFix.lean`): the commit
certificate's term bound on its log (L1a), the commit raised to a committed index (L3), the term
raise (L4), and case (B)'s snapshot base, with the term raised (the old branch's proof) or kept with
the vote (the pinned fork's `max(ciTerm, rt)`, bootstrap.go:778-781): its acknowledgements above
`ci` refuted, its campaign link through leader completeness (`lcMiss`). And the unarmed slot's
campaign-key close (`raft_slot_close`).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Enter
public import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.LeaderCompleteness

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI GMap go_etcd_io.raft.v3

section ghost
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- (L1a) **A commit certificate at a nonzero term `tm` bounds the terms of its log up to the
commit index**: by the bootstrap log (terms `1`) or by the certifying leader's log (`cq` at a term
`≤ tm`, which agrees with `F` below `c`: full-log matching), whose terms are at most its term. -/
theorem commitIn_termLe (γ : RaftNames) (F : List EntryM) (c tm : w64) :
    PlogWf base0 F → uint.Z tm ≠ 0 →
    ⊢ logRecs (GF := GF) γ base0 F -∗ commitIn γ F c tm -∗
      ⌜∀ (j x : w64), uint.Z j ≤ uint.Z c → plogTermAt base0 F j = some x → uint.Z x ≤ uint.Z tm⌝ := by
  intro Hwf Htm
  iintro #Hr #Hc
  ihave #Hj := commitIn_j γ F c tm $$ Hc
  unfold commitJ
  icases Hj with (%Hb | ⟨%t', %n, %G, #Hcq, %Hcn⟩)
  · -- the bootstrap log's prefix: every entry of term `1`
    icases logRecs_boot γ F Hwf $$ Hr with %HB
    ipureintro
    intro j x Hjc Hx
    have Hrng := plogTermAt_some_range _ _ _ _ Hx
    rw [base0_index] at Hrng
    by_cases Hj0 : uint.Z j = 0
    · -- the boundary: term `0`
      have : plogTermAt base0 F j = some (W64 0) := by
        unfold plogTermAt; rw [base0_index]
        simp only [show ¬ (uint.Z j < 0) by omega, Hj0, ↓reduceIte]; rfl
      rw [this] at Hx; cases Hx; word
    obtain ⟨e, He⟩ : ∃ e, F[(uint.Z j - 1).toNat]? = some e := by
      unfold plogLastIndexZ at Hrng; rw [base0_index] at Hrng
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hxe : x = e.Term' := by
      unfold plogTermAt at Hx; rw [base0_index] at Hx
      simp only [show ¬ (uint.Z j < 0) by omega, Hj0, ↓reduceIte] at Hx
      rw [show (uint.Z j - 0 - 1).toNat = (uint.Z j - 1).toNat by omega, He] at Hx
      simp at Hx; exact Hx.symm
    have := (HB _ e He (by omega)).2
    rw [Hxe, this]; word
  · -- a certificate: the leader's log agrees with `F` up to `c`, its terms at most `t' ≤ tm`
    obtain ⟨Hcn, Htt, Hag⟩ := Hcn
    icases cq_base γ t' n G $$ Hcq with ⟨%HGn, #Hf⟩
    icases leadFull_wf γ t' G $$ Hf with ⟨%HGp, #HGr⟩
    obtain ⟨HGwf, HGt⟩ := HGp
    have HGrng := plogTermAt_some_range _ _ _ _ HGn
    have HGc : (plogTermAt base0 G c).isSome :=
      plogTermAt_in_range base0 G c ⟨by rw [base0_index]; exact uint_Z_nonneg c, by omega⟩
    icases full_match γ G F c HGwf Hwf HGc Hag $$ HGr Hr with %HM
    ipureintro
    intro j x Hjc Hx
    have := HGt j x (by rw [HM j Hjc]; exact Hx)
    omega

/-- (L1a) **A commit certificate's log reaches its commit index**: the certifying log (the
bootstrap log, or the leader's, which reaches its quorum index `n ≥ c`) has a term at `c`, and `F`
has the same. -/
theorem commitIn_has (γ : RaftNames) (F : List EntryM) (c tm : w64) :
    ⊢ commitIn (GF := GF) γ F c tm -∗ ⌜(plogTermAt base0 F c).isSome⌝ := by
  iintro #Hc
  ihave #Hj := commitIn_j γ F c tm $$ Hc
  unfold commitJ
  icases Hj with (%Hb | ⟨%t', %n, %G, #Hcq, %Hcn⟩)
  · ipureintro
    rw [← Hb.2]
    exact plogTermAt_in_range base0 γ.reBoot c
      ⟨by rw [base0_index]; exact uint_Z_nonneg c,
       by unfold plogLastIndexZ; rw [base0_index]; omega⟩
  · obtain ⟨Hcn, -, Hag⟩ := Hcn
    icases cq_base γ t' n G $$ Hcq with ⟨%HGn, -⟩
    have HGrng := plogTermAt_some_range _ _ _ _ HGn
    ipureintro
    rw [← Hag]
    exact plogTermAt_in_range base0 G c ⟨by rw [base0_index]; exact uint_Z_nonneg c, by omega⟩

/-- (L3) **The commit raised to a committed index at a larger term, on a log agreeing there**: a
certificate of `F` at `c ≥ ci` and term `tm ≤ tm'`, for a log `F'` with records agreeing with `F`
at `ci`. -/
theorem commitIn_boot (γ : RaftNames) (F F' : List EntryM) (c ci tm tm' : w64) :
    PlogWf base0 F → PlogWf base0 F' → uint.Z ci ≤ uint.Z c → uint.Z tm ≤ uint.Z tm' →
    (plogTermAt base0 F ci).isSome → plogTermAt base0 F' ci = plogTermAt base0 F ci →
    ⊢ logRecs (GF := GF) γ base0 F -∗ logRecs γ base0 F' -∗ commitIn γ F c tm -∗
      commitIn γ F' ci tm' := by
  intro Hw Hw' Hle Htm Hs Heq
  iintro #Hr #Hr' #Hc
  ihave #Hc' := commitIn_le γ F c ci tm Hw Hle $$ Hr Hc
  iapply commitIn_move γ F F' ci tm tm' Htm Hw Hw' Hs Heq $$ Hr Hr' Hc'

/-- (L4) **The durable invariants across a term raise with the vote cleared and the new term's
campaign key closed** (no node running: the boot step's raise): every promise is of a term `≤
S.term < T`, so the vote map has no key `T`, the acknowledgements none at `T`, and the histories'
bound grows (`hist_mono`); the closed key gives the campaign link (`campNone`'s empty log) and the
closure. -/
theorem bootDur_raise (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) (T : w64) :
    uint.Z S.term < uint.Z T →
    durPers (GF := GF) γ id S E ⊢
      durPers γ id { S with term := T, vote := W64 0 } (E.add (.close T)) := by
  intro HT
  iintro #Hd
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hp, #HrS, #Hb, #Hfp, #Hvl, #Hhs, -, -, #Hci, #Hc, #Hinv, #Hai, -, -⟩
  obtain ⟨Hvh, Hak, Hcp, Hev, Hfull, Hwf, Hterms, Hbc, Hcl⟩ := Hp
  have Hfresh : E.camps !! T = none := by
    cases h : E.camps !! T with
    | none => rfl
    | some x => exfalso; have := Hcp T (by rw [h]; rfl); omega
  have Hvfresh : E.voted !! T = none := by
    cases h : E.voted !! T with
    | none => rfl
    | some x => exfalso; have := Hvh.1 T (by rw [h]; rfl); omega
  unfold durPers
  simp only [DurMaps.add, klOkD]
  iexists none, fp
  isplitr
  · ipureintro
    refine ⟨⟨fun t h => ?_, ?_⟩, fun k h => ?_, fun T' h => ?_, ?_, Hfull, Hwf,
      fun j x h => ?_, Hbc, Hcl⟩
    · have := Hvh.1 t h; simp only; omega
    · simp [Hvfresh]
    · have := Hak k h; (try simp only); omega
    · by_cases hT : T = T'
      · subst hT; (try simp only); omega
      · rw [GMap.lookup_insert_ne _ _ hT] at h; have := Hcp T' h; (try simp only); omega
    · obtain ⟨a, b, c, d⟩ := Hev
      exact ⟨a, fun e he => by have := b e he; (try simp only); omega, c, d⟩
    · have := Hterms j x h; (try simp only); omega
  isplitr; · iexact HrS
  isplitr; · iexact Hb
  isplitr; · iexact Hfp
  isplitr
  · iapply BigSepM.bigSepM_impl $$ Hvl
    iintro !> %k %x %_ ⟨%Hx, #H⟩
    isplitr; · ipureintro; omega
    iexact H
  isplitr
  · iapply BigSepM.bigSepM_impl $$ Hhs
    iintro !> %k %_u %_ #H
    iapply hist_mono γ _ k.1 k.2 (bndD S kd) _ ?_ $$ H
    unfold bndD; cases kd <;> simp only <;> omega
  isplitr; · ipureintro; trivial
  isplitr
  · iapply BigSepM.bigSepM_impl $$ Hhs
    iintro !> %k %_u %Hk -
    iintro %Hkt
    exfalso
    have Hk' : E.acks !! k = some _u := Hk
    have h2 := Hak k (by rw [Hk']; rfl)
    have h1 : k.1 = T := Hkt.1
    rw [h1] at h2; omega
  isplitr
  · iapply commitIn_agree γ (fp ++ S.ents) (fp ++ S.ents) S.commit S.term T (by omega) rfl rfl $$ Hci
  isplitr; · iexact Hc
  isplitr; · iexact Hinv
  isplitr
  · iintro !> #Hf
    iapply Hai
    iapply durFrags_mono γ id E
      { voted := E.voted, acks := E.acks, camps := <[T := campNone]> E.camps, vlogs := E.vlogs,
        evs := E.evs } (DurLe_add E (.close T) Hfresh) $$ Hf
  isplitr
  · iapply campLink_close γ id E.camps T
    iapply campLink_none γ id E.camps T _ Hfresh
  · unfold campSet; ileft; ipureintro; right; simp

/-- (L5) **The durable invariants across a commit raise within the log** (branch A of the boot
step: the log holds the committed entry at `ci`): a certificate of a log `F` with records at `c ≥ ci`
and a term `≤ S.term`, agreeing with `S`'s log at `ci`, gives `ci`'s certificate in `S`'s full log
(`commitIn_boot`) and its committed prefix (`full_take_eq`); the acknowledgements above `ci` are
among those above `S.commit`. -/
theorem durPers_commitRaise (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps)
    (F : List EntryM) (ci c tm : w64) :
    uint.Z S.commit ≤ uint.Z ci → (plogTermAt S.base S.ents ci).isSome →
    PlogWf base0 F → uint.Z ci ≤ uint.Z c → uint.Z tm ≤ uint.Z S.term →
    plogTermAt base0 F ci = plogTermAt S.base S.ents ci →
    durPers (GF := GF) γ id S E ∗ logRecs γ base0 F ∗ commitIn γ F c tm ∗
        isCommitted γ (F.take (uint.Z c).toNat) ⊢
      durPers γ id { S with commit := ci } E := by
  intro Hsc Hsome HwF Hcic Htm HagF
  iintro ⟨#Hd, #HrF, #HcF, #HkF⟩
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hp, #HrS, #Hb, #Hfp, #Hvl, #Hhs, #Hkl, #Haa, -, -, #Hinv, #Hai, #Hcl, #Hclo⟩
  obtain ⟨Hvh, Hak, Hcp, Hev, Hfull, Hwf, Hterms, Hbc, Hcl2⟩ := Hp
  have HwFull := full_wf _ _ _ Hfull Hwf
  ihave #HrFull := logRecs_full γ S.base fp S.ents Hfull $$ Hfp HrS
  obtain ⟨x, Hx⟩ := Option.isSome_iff_exists.mp Hsome
  have Hrng := plogTermAt_some_range _ _ _ _ Hx
  have Hfat : plogTermAt base0 (fp ++ S.ents) ci = plogTermAt S.base S.ents ci :=
    full_term_at _ _ _ _ Hfull Hrng.1
  have HsomeF : (plogTermAt base0 F ci).isSome := by rw [HagF]; exact Hsome
  have hbnd : bndD { S with commit := ci } kd = bndD S kd := by cases kd <;> rfl
  have hkl : klOkD (GF := GF) γ id { S with commit := ci } kd = klOkD γ id S kd := by cases kd <;> rfl
  unfold durPers
  iexists kd, fp
  rw [hbnd, hkl]
  dsimp only
  isplitr
  · ipureintro
    exact ⟨Hvh, Hak, Hcp, Hev, Hfull, Hwf, Hterms, by omega, by omega⟩
  isplitr; · iexact HrS
  isplitr; · iexact Hb
  isplitr; · iexact Hfp
  isplitr; · iexact Hvl
  isplitr; · iexact Hhs
  isplitr; · iexact Hkl
  isplitr
  · iapply BigSepM.bigSepM_impl $$ Haa
    iintro !> %k %_u %_ #H %Hk
    iapply H
    exact ⟨Hk.1, by have := Hk.2; omega⟩
  isplitr
  · iapply commitIn_boot γ F (fp ++ S.ents) c ci tm S.term HwF HwFull Hcic Htm HsomeF
      (by rw [Hfat, HagF]) $$ HrF HrFull HcF
  isplitr
  · icases full_take_eq γ F (fp ++ S.ents) ci HwF HwFull HsomeF (by rw [Hfat, HagF]) $$ HrF HrFull
      with %Htk
    rw [← Htk]
    iapply isCommitted_mono γ (F.take (uint.Z ci).toNat) (F.take (uint.Z c).toNat)
      (List.take_prefix_take_left (by omega)) $$ HkF
  isplitr; · iexact Hinv
  isplitr; · iexact Hai
  isplitr; · iexact Hcl
  iexact Hclo

/-- The durable state of branch B of the boot step (`raftBootFix`'s second case, at the term `Tn`
and vote `v`): the empty log at the base `(t, ci)`. -/
def bootSnapState (Tn v t ci : w64) : RaftState :=
  { term := Tn, vote := v, base := entryID.mk t ci, ents := [], commit := ci }

/-- A full log's prefix of length `n` has its terms at the indices up to `n`. -/
theorem bootTermAt_take (F : List EntryM) (n : Nat) (j : w64) (h : uint.Z j ≤ n) :
    plogTermAt base0 (F.take n) j = plogTermAt base0 F j := by
  unfold plogTermAt
  simp only [base0_index]
  by_cases h1 : uint.Z j < 0
  · simp [h1]
  by_cases h2 : uint.Z j = 0
  · simp [h1, h2]
  simp only [h1, h2, ↓reduceIte]
  rw [List.getElem?_take, if_pos (by omega)]

/-- A full log's prefix of length `ci` has no term past `ci`. -/
theorem bootTermAt_take_none (F : List EntryM) (ci j : w64) (h : uint.Z ci < uint.Z j) :
    plogTermAt base0 (F.take (uint.Z ci).toNat) j = none := by
  have := uint_Z_nonneg ci
  unfold plogTermAt
  simp only [base0_index, show ¬ (uint.Z j < 0) by omega, show ¬ (uint.Z j = 0) by omega,
    ↓reduceIte]
  rw [List.getElem?_take, if_neg (by omega)]
  rfl

/-- Histories across a cut at `L`: the new log `F'` is `Y` up to `L` and empty past it, `Y` is
an `okL` log at every index up to `L`, and the old log `F` disagreed with `Y` at `L`
(`hist_replace` with the replaced range starting at `1` and an `okL` log in place of a leader's).
-/
theorem bootHist_cut (γ : RaftNames) (F F' Y : List EntryM) (t i : w64) (B B' : Int) (L : w64) :
    B ≤ B' → 0 < uint.Z L →
    (∀ j : w64, uint.Z j ≤ uint.Z L →
       plogTermAt base0 F' j = plogTermAt base0 Y j ∧ (plogTermAt base0 Y j).isSome) →
    plogTermAt base0 F L ≠ plogTermAt base0 Y L →
    (∀ j : w64, uint.Z L < uint.Z j → plogTermAt base0 F' j = none) →
    ⊢ (∀ (j : w64), ∀ (_ : uint.Z j ≤ uint.Z L), okL (GF := GF) γ t B' j Y) -∗
      hist γ F t i B -∗ hist γ F' t i B' := by
  intro HB HL Hmid Hdiff Hhigh
  iintro #HY #Hh
  unfold hist
  iintro %j %Hj
  by_cases HjL : uint.Z j ≤ uint.Z L
  · obtain ⟨Heq, Hs⟩ := Hmid j HjL
    ileft; iexists Y
    isplitr; · iapply HY $$ %j %HjL
    ipureintro; rw [Heq]; exact ⟨Hs, rfl⟩
  · iright
    have HsY := (Hmid L (Int.le_refl _)).2
    icases Hh $$ %L %(⟨HL, by omega⟩ : 0 < uint.Z L ∧ uint.Z L ≤ uint.Z i) with
      (⟨%X, #HX, %Hs⟩ | ⟨%j', %X1, %X2, %Hj', #H1, #H2, %Hd⟩)
    · iexists L, X, Y
      isplitr; · ipureintro; omega
      isplitr; · iapply okL_mono γ t B B' L X HB $$ HX
      isplitr; · iapply HY $$ %L %(Int.le_refl _)
      ipureintro; exact ⟨Hs.1, HsY, by rw [Hs.2]; exact Hdiff⟩
    · iexists j', X1, X2
      isplitr; · ipureintro; omega
      isplitr; · iapply okL_mono γ t B B' j' X1 HB $$ H1
      isplitr; · iapply okL_mono γ t B B' j' X2 HB $$ H2
      ipureintro; exact Hd

/-- A node whose votes are all of terms below `T` is in no quorum that won `T`: a member's vote
for the winner would be in its vote map (`durShares`'s authority). -/
theorem durShares_noVote (γ : RaftNames) (id : w64) (Q : Qp) (E : DurMaps) (ldr T : w64)
    (q : GSet w64) :
    (∀ t, (E.voted !! t).isSome → uint.Z t < uint.Z T) →
    ⊢ durShares (GF := GF) γ id Q E -∗ isWin γ ldr T q -∗ ⌜id ∉ q⌝ ∗ durShares γ id Q E := by
  intro Hlt
  iintro Hsh #Hw
  by_cases hq : id ∈ q
  · ihave #Hvs := isWin_votes γ ldr T q $$ Hw
    ihave #Hv := BigSepM.bigSepM_lookup (Φ := fun v _ => isVote (GF := GF) γ v T ldr)
      ((GMap.elem_of_gset _ _).mp hq) $$ Hvs
    unfold durShares isVote
    icases Hsh with ⟨%γv, %γa, %γc, %γl, %γe, %Hn, Hv', Ha, Hc, Hl, He⟩
    icases Hv with ⟨%γv', %Hγv', #Hf⟩
    rw [Hn.1] at Hγv'; cases Hγv'
    ihave %Hk := ghost_map_lookup $$ Hv' Hf
    have := Hlt T (by rw [Hk]; rfl)
    exact absurd this (Int.lt_irrefl _)
  · iframe Hsh
    ipureintro; exact hq

/-- (L6b, one acknowledgement, a certificate `cq t' n G` with `ci ≤ c ≤ n`) The cut keeps a
history: `G` agrees with `F` up to `c` and is an `okL` log of `t` at every index up to `ci` -- as
the leader's log of `t' ≥ t`, or as a committed log of `t' < t`. -/
theorem bootB_hist_cert (γ : RaftNames) (Fo F G : List EntryM) (ci c n t' t Ta i : w64)
    (B B' : Int) :
    B ≤ B' → uint.Z t' < B' → 0 < uint.Z ci → uint.Z ci ≤ uint.Z c → uint.Z c ≤ uint.Z n →
    plogTermAt base0 F ci = some t → plogTermAt base0 Fo ci ≠ some t →
    (∀ j : w64, uint.Z j ≤ uint.Z c → plogTermAt base0 G j = plogTermAt base0 F j) →
    ⊢ cq (GF := GF) γ t' n G -∗ hist γ Fo Ta i B -∗ hist γ (F.take (uint.Z ci).toNat) Ta i B' := by
  intro HB Ht' Hci0 Hcic Hcn HtF Hdiff HM
  iintro #Hcq #Hh
  icases cq_base γ t' n G $$ Hcq with ⟨-, #Hf⟩
  ihave #HY : (∀ (j : w64), ∀ (_ : uint.Z j ≤ uint.Z ci), okL (GF := GF) γ Ta B' j G) $$ []
  · iintro %j %Hj
    unfold okL
    by_cases Hta : uint.Z Ta ≤ uint.Z t'
    · ileft; iexists t'
      isplitr; · ipureintro; omega
      iexact Hf
    · iright; ileft; iexists t', n
      isplitr; · ipureintro; omega
      iexact Hcq
  iapply bootHist_cut γ Fo (F.take (uint.Z ci).toNat) G Ta i B B' ci HB Hci0
    (fun j hj => by
      rw [bootTermAt_take F _ j (by omega), HM j (by omega)]
      exact ⟨rfl, full_term_at_some F j ci (by rw [HtF]; rfl) hj⟩)
    (by rw [HM ci Hcic, HtF]; exact Hdiff)
    (fun j hj => bootTermAt_take_none F ci j hj) $$ HY Hh

/-- (L6b, one acknowledgement, the certificate the bootstrap log, `ci` within it) The cut keeps a
history: `F`'s prefix is the bootstrap log's, an `okL` log at every index within it. -/
theorem bootB_hist_boot (γ : RaftNames) (Fo F : List EntryM) (ci t Ta i : w64) (B B' : Int) :
    B ≤ B' → 0 < uint.Z ci → uint.Z ci ≤ γ.reBoot.length →
    plogTermAt base0 F ci = some t → plogTermAt base0 Fo ci ≠ some t →
    F.take (uint.Z ci).toNat = γ.reBoot.take (uint.Z ci).toNat →
    ⊢ hist (GF := GF) γ Fo Ta i B -∗ hist γ (F.take (uint.Z ci).toNat) Ta i B' := by
  intro HB Hci0 Hcib HtF Hdiff Htk
  iintro #Hh
  ihave #HY : (∀ (j : w64), ∀ (_ : uint.Z j ≤ uint.Z ci), okL (GF := GF) γ Ta B' j γ.reBoot) $$ []
  · iintro %j %Hj
    unfold okL
    iright; iright
    ipureintro; exact ⟨by omega, rfl⟩
  have HB' : ∀ j : w64, uint.Z j ≤ uint.Z ci →
      plogTermAt base0 γ.reBoot j = plogTermAt base0 F j := fun j hj => by
    rw [← bootTermAt_take F (uint.Z ci).toNat j (by omega), Htk,
      bootTermAt_take _ (uint.Z ci).toNat j (by omega)]
  iapply bootHist_cut γ Fo (F.take (uint.Z ci).toNat) γ.reBoot Ta i B B' ci HB Hci0
    (fun j hj => by
      rw [bootTermAt_take F _ j (by omega), HB' j hj]
      exact ⟨rfl, full_term_at_some F j ci (by rw [HtF]; rfl) hj⟩)
    (by rw [HB' ci (Int.le_refl _), HtF]; exact Hdiff)
    (fun j hj => bootTermAt_take_none F ci j hj) $$ HY Hh


/-- A no-leader-known state's `klOkD` reads only its term and vote. -/
theorem bootKlOkD_congr (γ : RaftNames) (id : w64) (S S' : RaftState) (kd : Option w64) :
    S'.term = S.term → S'.vote = S.vote → klOkD (GF := GF) γ id S' kd = klOkD γ id S kd := by
  intro h1 h2
  cases kd <;> simp only [klOkD, h1, h2]

/-- (L6b, design N3; 2026-12-10 for the approved text: the term `Tn ≥ S.term` raised or kept, the
vote `v` cleared on a raise and kept otherwise) **The acknowledgements' histories in branch B**: the
full log replaced by the committed prefix `F.take ci` of a certified log `F` (certificate at
`c ≥ ci`, term `rt ≤ Tn`), where the old full log disagrees with `F` at `ci`. Each entered
acknowledgement keeps its history (`bootHist_cut`, from an `okL` log agreeing with `F` through `ci`:
the bootstrap log, or the certificate's log, as its leader's log when the acknowledgement's term is
at most the certificate's `t'` and as a committed log otherwise). The known leader: kept when the
term is (`bootKlOkD_congr`), else `t'`'s leader when `t' = Tn` (`klOkD`: no vote at `Tn` when the vote is
cleared, `durShares_noVote`), else none. Opens no invariant. -/
theorem bootB_hists (Em : CoPset) (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps)
    (kd : Option w64) (fp F : List EntryM) (ci c rt Tn v t : w64) :
    FullOk S.base fp → PlogWf base0 F →
    0 < uint.Z ci → uint.Z ci ≤ uint.Z c →
    plogTermAt base0 F ci = some t → plogTermAt S.base S.ents ci ≠ some t →
    uint.Z S.term ≤ uint.Z Tn → uint.Z rt ≤ uint.Z Tn →
    (v = W64 0 → ∀ t0, (E.voted !! t0).isSome → uint.Z t0 < uint.Z Tn) →
    (Tn = S.term → v = S.vote) → uint.Z S.base.index' ≤ uint.Z ci →
    ⊢ logRecs (GF := GF) γ base0 F -∗ commitIn γ F c rt -∗ klOkD γ id S kd -∗
      ([∗map] k ↦ _u ∈ E.acks, hist γ (fp ++ S.ents) k.1 k.2 (bndD S kd)) -∗
      durShares γ id (1 : Qp).half E ={Em}=∗
      durShares γ id (1 : Qp).half E ∗ ∃ kd' : Option w64,
        klOkD γ id (bootSnapState Tn v t ci) kd' ∗
        [∗map] k ↦ _u ∈ E.acks,
          hist γ (F.take (uint.Z ci).toNat) k.1 k.2 (bndD (bootSnapState Tn v t ci) kd') := by
  intro Hfull HwF Hci0 Hcic HtF HtS HT HrT Hvz Hkeep Hbi
  iintro #HrF #HcF #Hkl Hhs Hsh
  have Hdiff : plogTermAt base0 (fp ++ S.ents) ci ≠ some t := by
    rw [full_term_at _ _ _ _ Hfull Hbi]; exact HtS
  -- the known leader kept with the term, or dropped on a raise
  ihave ⟨%kk, #Hkk, %Hbk⟩ : ∃ kk : Option w64, klOkD (GF := GF) γ id (bootSnapState Tn v t ci) kk ∗
      ⌜bndD S kd ≤ bndD (bootSnapState Tn v t ci) kk ∧ uint.Z Tn ≤ bndD (bootSnapState Tn v t ci) kk⌝ $$ []
  · by_cases hTe : Tn = S.term
    · iexists kd
      rw [bootKlOkD_congr γ id S (bootSnapState Tn v t ci) kd (by simp [bootSnapState, hTe])
        (by simp [bootSnapState, Hkeep hTe])]
      iframe Hkl
      ipureintro
      unfold bndD bootSnapState; cases kd <;> simp only [hTe] <;> omega
    · have hlt : uint.Z S.term < uint.Z Tn := by
        have : uint.Z S.term ≠ uint.Z Tn := fun h => hTe (uint_Z_inj.mp h).symm
        omega
      iexists none
      isplitr; · unfold klOkD; ipureintro; trivial
      ipureintro
      unfold bndD bootSnapState; cases kd <;> simp only <;> omega
  ihave #Hj := commitIn_j γ F c rt $$ HcF
  iunfold commitJ at Hj
  icases Hj with (%Hb | ⟨%t', %n, %G, #Hcq, %Hcn⟩)
  · -- the bootstrap log: `F`'s prefix up to `ci` is the bootstrap log's
    icases logRecs_boot_take γ F HwF $$ HrF with %Htk0
    have HtR := plogTermAt_some_range _ _ _ _ HtF
    unfold plogLastIndexZ at HtR; rw [base0_index] at HtR
    have Htk := Htk0 (uint.Z ci).toNat (by omega) (by omega)
    imodintro
    iframe Hsh
    iexists kk
    iframe Hkk
    iapply BigSepM.bigSepM_impl $$ Hhs
    iintro !> %k %_u %_Hk #Hh
    iapply bootB_hist_boot γ (fp ++ S.ents) F ci t k.1 k.2 (bndD S kd)
      (bndD (bootSnapState Tn v t ci) kk) Hbk.1 Hci0 (by omega)
      HtF Hdiff Htk $$ Hh
  · -- a certificate `cq t' n G`: `G` agrees with `F` up to `c`
    obtain ⟨Hcn, Htr, Hag⟩ := Hcn
    icases cq_base γ t' n G $$ Hcq with ⟨%HGn, #Hf⟩
    icases leadFull_wf γ t' G $$ Hf with ⟨%HGp, #HGr⟩
    have HGc : (plogTermAt base0 G c).isSome := full_term_at_some G c n (by rw [HGn]; rfl) Hcn
    icases full_match γ G F c HGp.1 HwF HGc Hag $$ HGr HrF with %HM
    by_cases Htn : uint.Z t' = uint.Z Tn
    · -- the certificate's term is `Tn`: its leader is known, the bound `Tn + 1`
      have HtT : t' = Tn := uint_Z_inj.mp Htn
      icases leadFull_camp γ t' G $$ Hf with ⟨%ldr, %F0, #Hl, -, -⟩
      iunfold isLeader at Hl
      icases Hl with ⟨%q, #Hw⟩
      ihave ⟨%Hnq, Hsh⟩ : ⌜v = W64 0 → id ∉ q⌝ ∗ durShares γ id (1 : Qp).half E $$ [Hsh]
      · by_cases hv : v = W64 0
        · icases durShares_noVote γ id _ E ldr t' q
            (fun t0 h => by have := Hvz hv t0 h; omega) $$ Hsh Hw with ⟨%Hq, Hsh⟩
          iframe Hsh
          ipureintro; intro _; exact Hq
        · iframe Hsh
          ipureintro; intro h; exact absurd h hv
      imodintro
      iframe Hsh
      iexists some ldr
      isplitr
      · unfold klOkD bootSnapState
        dsimp only
        iexists q
        rw [← HtT]
        iframe Hw
        ipureintro; exact Hnq
      iapply BigSepM.bigSepM_impl $$ Hhs
      iintro !> %k %_u %_Hk #Hh
      iapply bootB_hist_cert γ (fp ++ S.ents) F G ci c n t' t k.1 k.2 (bndD S kd)
        (bndD (bootSnapState Tn v t ci) (some ldr))
        (by unfold bndD bootSnapState; dsimp only; unfold bndD at Hbk; cases kd <;> simp only at Hbk ⊢ <;> omega)
        (by unfold bndD bootSnapState; dsimp only; omega) Hci0 Hcic Hcn HtF Hdiff HM $$ Hcq Hh
    · imodintro
      iframe Hsh
      iexists kk
      iframe Hkk
      iapply BigSepM.bigSepM_impl $$ Hhs
      iintro !> %k %_u %_Hk #Hh
      iapply bootB_hist_cert γ (fp ++ S.ents) F G ci c n t' t k.1 k.2 (bndD S kd)
        (bndD (bootSnapState Tn v t ci) kk) Hbk.1
        (by omega) Hci0 Hcic Hcn HtF Hdiff HM $$ Hcq Hh

/-- (L6a) **The durable invariants of branch B with a term raise** (the log replaced by the committed
prefix `F.take ci`, at the base `(t, ci)`, the term raised to `Tn` with the vote cleared and its
campaign key closed), given the acknowledgements' histories and the known leader in the new log (`bootB_hists`).
-/
theorem durPers_snapRaise (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) (F : List EntryM)
    (ci c rt Tn t : w64) (kd' : Option w64) :
    uint.Z S.term < uint.Z Tn → uint.Z rt ≤ uint.Z Tn → uint.Z ci ≤ uint.Z c → 0 < uint.Z ci →
    PlogWf base0 F → plogTermAt base0 F ci = some t →
    (∀ (j x : w64), uint.Z j ≤ uint.Z c → plogTermAt base0 F j = some x → uint.Z x ≤ uint.Z rt) →
    durPers (GF := GF) γ id S E ∗ logRecs γ base0 F ∗ commitIn γ F c rt ∗
        isCommitted γ (F.take (uint.Z c).toNat) ∗ klOkD γ id (bootSnapState Tn (W64 0) t ci) kd' ∗
        ([∗map] k ↦ _u ∈ E.acks,
          hist γ (F.take (uint.Z ci).toNat) k.1 k.2 (bndD (bootSnapState Tn (W64 0) t ci) kd')) ⊢
      durPers γ id (bootSnapState Tn (W64 0) t ci) (E.add (.close Tn)) := by
  intro HT HrT Hcic Hci0 HwF HtF HtermF
  iintro ⟨#Hd, #HrF, #HcF, #HkF, #Hkl', #Hhs'⟩
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hp, -, -, -, #Hvl, -, -, -, -, -, #Hinv, #Hai, -, -⟩
  obtain ⟨Hvh, Hak, Hcp, Hev, -, -, -, -, -⟩ := Hp
  have Hfresh : E.camps !! Tn = none := by
    cases h : E.camps !! Tn with
    | none => rfl
    | some x => exfalso; have := Hcp Tn (by rw [h]; rfl); omega
  have Hvfresh : E.voted !! Tn = none := by
    cases h : E.voted !! Tn with
    | none => rfl
    | some x => exfalso; have := Hvh.1 Tn (by rw [h]; rfl); omega
  have HtR := plogTermAt_some_range _ _ _ _ HtF
  rw [base0_index] at HtR
  have HfB : FullOk (entryID.mk t ci) (F.take (uint.Z ci).toNat) := FullOk_take F t ci HwF HtF
  have HwT : PlogWf base0 (F.take (uint.Z ci).toNat) := PlogWf_take _ _ _ HwF
  have HtT : plogTermAt base0 (F.take (uint.Z ci).toNat) ci = plogTermAt base0 F ci :=
    bootTermAt_take F _ ci (by omega)
  have HsomeF : (plogTermAt base0 F ci).isSome := by rw [HtF]; rfl
  have Hnil : F.take (uint.Z ci).toNat ++ ([] : List EntryM) = F.take (uint.Z ci).toNat :=
    List.append_nil _
  have HlenT : ((F.take (uint.Z ci).toNat).length : Int) = uint.Z ci := HfB.1
  iunfold bootSnapState at Hkl'
  iunfold bootSnapState at Hhs'
  unfold durPers
  iexists kd', F.take (uint.Z ci).toNat
  simp only [bootSnapState, DurMaps.add]
  rw [Hnil]
  isplitr
  · ipureintro
    refine ⟨⟨fun t' h => ?_, ?_⟩, fun k h => ?_, fun T' h => ?_, ?_, HfB, fun k e h => by simp at h,
      fun j x h => ?_, Int.le_refl _, ?_⟩
    · have := Hvh.1 t' h; (try simp only); omega
    · simp [Hvfresh]
    · have := Hak k h; (try simp only); omega
    · by_cases hT : Tn = T'
      · subst hT; (try simp only); omega
      · rw [GMap.lookup_insert_ne _ _ hT] at h; have := Hcp T' h; (try simp only); omega
    · obtain ⟨a, b, c, d⟩ := Hev
      exact ⟨a, fun e he => by have := b e he; (try simp only); omega, c, d⟩
    · have Hr := plogTermAt_some_range _ _ _ _ h
      unfold plogLastIndexZ at Hr; rw [base0_index] at Hr
      have Hj : uint.Z j ≤ uint.Z ci := by (try simp only); omega
      rw [bootTermAt_take F _ j (by (try simp only); omega)] at h
      have := HtermF j x (by (try simp only); omega) h; (try simp only); omega
    · unfold plogLastIndexZ; simp
  isplitr; · unfold logRecs; simp only [List.length_nil]; iempintro
  isplitr
  · unfold baseOk
    iright
    obtain ⟨e, He, Hei, Het⟩ := plogTermAt_some_entry base0 F ci t (PlogWf_wfR _ _ HwF) HtF
      (by rw [base0_index]; omega)
    rw [base0_index] at He
    ihave ⟨%pt, -, #Her⟩ := logRecs_lookup γ F _ e He
      (by have := uint_Z_lt ci; omega) $$ HrF
    unfold isSnapMeta
    iexists e
    isplitr
    · unfold isEntry; iexists pt; iexact Her
    ipureintro; exact ⟨Het, Hei⟩
  isplitr; · iapply logRecs_take γ F _ $$ HrF
  isplitr
  · iapply BigSepM.bigSepM_impl $$ Hvl
    iintro !> %k %x %_ ⟨%Hx, #H⟩
    isplitr; · ipureintro; omega
    iexact H
  isplitr; · iexact Hhs'
  isplitr; · iexact Hkl'
  isplitr
  · iapply BigSepM.bigSepM_impl $$ Hhs'
    iintro !> %k %_u %Hk -
    iintro %Hkt
    exfalso
    have Hk' : E.acks !! k = some _u := Hk
    have h2 := Hak k (by rw [Hk']; rfl)
    have h1 : k.1 = Tn := Hkt.1
    rw [h1] at h2; omega
  isplitr
  · ihave #HrTk := logRecs_take γ F (uint.Z ci).toNat $$ HrF
    iapply commitIn_boot γ F (F.take (uint.Z ci).toNat) c ci rt Tn HwF HwT Hcic HrT HsomeF HtT
      $$ HrF HrTk HcF
  isplitr
  · rw [List.take_take, Nat.min_self]
    iapply isCommitted_mono γ (F.take (uint.Z ci).toNat) (F.take (uint.Z c).toNat)
      (List.take_prefix_take_left (by omega)) $$ HkF
  isplitr; · iexact Hinv
  isplitr
  · iintro !> #Hf
    iapply Hai
    iapply durFrags_mono γ id E
      { voted := E.voted, acks := E.acks, camps := <[Tn := campNone]> E.camps, vlogs := E.vlogs,
        evs := E.evs } (DurLe_add E (.close Tn) Hfresh) $$ Hf
  isplitr
  · iapply campLink_close γ id E.camps Tn
    iapply campLink_none γ id E.camps Tn _ Hfresh
  · unfold campSet; ileft; ipureintro; right; simp


/-- (L6a′, 2026-12-10) **The durable invariants of branch B without a term raise** (the pinned fork:
`max(ciTerm, rt) ≤ S.term`, the term and vote kept, bootstrap.go:778-781): the log replaced by the
committed prefix `F.take ci` at the base `(t, ci)`, the maps unchanged; given the histories and known
leader in the new log (`bootB_hists`), no acknowledgement of the term above `ci` (`bootKeep_noAck`)
and the campaign link of the new log (`bootKeep_campLink`). -/
theorem durPers_snapKeep (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) (F : List EntryM)
    (ci c rt t : w64) (kd' : Option w64) :
    uint.Z rt ≤ uint.Z S.term → uint.Z ci ≤ uint.Z c → 0 < uint.Z ci →
    PlogWf base0 F → plogTermAt base0 F ci = some t →
    (∀ (j x : w64), uint.Z j ≤ uint.Z c → plogTermAt base0 F j = some x → uint.Z x ≤ uint.Z rt) →
    (∀ i : w64, (E.acks !! (S.term, i)).isSome → uint.Z i ≤ uint.Z ci) →
    durPers (GF := GF) γ id S E ∗ logRecs γ base0 F ∗ commitIn γ F c rt ∗
        isCommitted γ (F.take (uint.Z c).toNat) ∗ klOkD γ id (bootSnapState S.term S.vote t ci) kd' ∗
        ([∗map] k ↦ _u ∈ E.acks,
          hist γ (F.take (uint.Z ci).toNat) k.1 k.2 (bndD (bootSnapState S.term S.vote t ci) kd')) ∗
        campLink γ id E.camps S.term (F.take (uint.Z ci).toNat) ⊢
      durPers γ id (bootSnapState S.term S.vote t ci) E := by
  intro HrT Hcic Hci0 HwF HtF HtermF Hna
  iintro ⟨#Hd, #HrF, #HcF, #HkF, #Hkl', #Hhs', #Hlk'⟩
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hp, -, -, -, #Hvl, -, -, -, -, -, #Hinv, #Hai, -, #Hset⟩
  obtain ⟨Hvh, Hak, Hcp, Hev, -, -, -, -, -⟩ := Hp
  have HtR := plogTermAt_some_range _ _ _ _ HtF
  rw [base0_index] at HtR
  have HfB : FullOk (entryID.mk t ci) (F.take (uint.Z ci).toNat) := FullOk_take F t ci HwF HtF
  have HwT : PlogWf base0 (F.take (uint.Z ci).toNat) := PlogWf_take _ _ _ HwF
  have HtT : plogTermAt base0 (F.take (uint.Z ci).toNat) ci = plogTermAt base0 F ci :=
    bootTermAt_take F _ ci (by omega)
  have HsomeF : (plogTermAt base0 F ci).isSome := by rw [HtF]; rfl
  have Hnil : F.take (uint.Z ci).toNat ++ ([] : List EntryM) = F.take (uint.Z ci).toNat :=
    List.append_nil _
  have HlenT : ((F.take (uint.Z ci).toNat).length : Int) = uint.Z ci := HfB.1
  iunfold bootSnapState at Hkl'
  iunfold bootSnapState at Hhs'
  unfold durPers
  iexists kd', F.take (uint.Z ci).toNat
  simp only [bootSnapState]
  rw [Hnil]
  isplitr
  · ipureintro
    refine ⟨Hvh, Hak, Hcp, Hev, HfB, fun k e h => by simp at h, fun j x h => ?_, Int.le_refl _, ?_⟩
    · have Hr := plogTermAt_some_range _ _ _ _ h
      unfold plogLastIndexZ at Hr; rw [base0_index] at Hr
      rw [bootTermAt_take F _ j (by (try simp only); omega)] at h
      have := HtermF j x (by (try simp only); omega) h; (try simp only); omega
    · unfold plogLastIndexZ; simp
  isplitr; · unfold logRecs; simp only [List.length_nil]; iempintro
  isplitr
  · unfold baseOk
    iright
    obtain ⟨e, He, Hei, Het⟩ := plogTermAt_some_entry base0 F ci t (PlogWf_wfR _ _ HwF) HtF
      (by rw [base0_index]; omega)
    rw [base0_index] at He
    ihave ⟨%pt, -, #Her⟩ := logRecs_lookup γ F _ e He
      (by have := uint_Z_lt ci; omega) $$ HrF
    unfold isSnapMeta
    iexists e
    isplitr
    · unfold isEntry; iexists pt; iexact Her
    ipureintro; exact ⟨Het, Hei⟩
  isplitr; · iapply logRecs_take γ F _ $$ HrF
  isplitr; · iexact Hvl
  isplitr; · iexact Hhs'
  isplitr; · iexact Hkl'
  isplitr
  · iapply BigSepM.bigSepM_impl $$ Hhs'
    iintro !> %k %_u %Hk -
    iintro %Hkt
    exfalso
    have Hk' : E.acks !! k = some _u := Hk
    obtain ⟨Hk1, Hk2⟩ := Hkt
    have Hkk : k = (S.term, k.2) := Prod.ext Hk1 rfl
    have := Hna k.2 (by rw [← Hkk, Hk']; rfl)
    omega
  isplitr
  · ihave #HrTk := logRecs_take γ F (uint.Z ci).toNat $$ HrF
    iapply commitIn_boot γ F (F.take (uint.Z ci).toNat) c ci rt S.term HwF HwT Hcic HrT HsomeF HtT
      $$ HrF HrTk HcF
  isplitr
  · rw [List.take_take, Nat.min_self]
    iapply isCommitted_mono γ (F.take (uint.Z ci).toNat) (F.take (uint.Z c).toNat)
      (List.take_prefix_take_left (by omega)) $$ HkF
  isplitr; · iexact Hinv
  isplitr; · iexact Hai
  isplitr; · iexact Hlk'
  iexact Hset

private theorem bootKeep_pure {P : IProp GF} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ P ∗ ⌜φ⌝ :=
  (and_intro .rfl h).trans persistent_and_sep.1

/-- `bootKeep_noAck`'s core, over the vote table. -/
private theorem bootKeep_noAckCore (γ : RaftNames) (S : RaftState) (E : DurMaps) (F fp : List EntryM)
    (ci c rt t : w64) :
    uint.Z rt ≤ uint.Z S.term → PlogWf base0 F → uint.Z ci ≤ uint.Z c →
    uint.Z c ≤ F.length → plogTermAt base0 F ci = some t → plogTermAt S.base S.ents ci ≠ some t →
    uint.Z S.base.index' < uint.Z ci → uint.Z S.commit < uint.Z ci →
    FullOk S.base fp → PlogWf base0 (fp ++ S.ents) →
    votesTbl (GF := GF) γ ∗
      ([∗map] k ↦ _u ∈ E.acks, ∀ (_ : k.1 = S.term ∧ uint.Z S.commit < uint.Z k.2),
        ackAgree γ S.base S.ents k.1 k.2) ∗
      logRecs γ base0 F ∗ commitJ γ F c rt ∗ logRecs γ base0 (fp ++ S.ents) ⊢
      ⌜∀ i : w64, (E.acks !! (S.term, i)).isSome → uint.Z i ≤ uint.Z ci⌝ := by
  intro HrT HwF Hcic HcL HtF HtS Hbi Hsc Hfull HwFull
  iintro ⟨Htbl, #Haa, #HrF, #Hcj, #HrFull⟩
  iapply (pure_forall (PROP := IProp GF)).2
  iintro %i
  by_cases hs : (E.acks !! (S.term, i)).isSome
  rotate_left
  · ipureintro; intro h; exact absurd h hs
  by_cases hle : uint.Z i ≤ uint.Z ci
  · ipureintro; intro _; exact hle
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
  ihave #Ha := BigSepM.bigSepM_lookup (m := E.acks) (Φ := fun (k : w64 × w64) (_u : Unit) =>
    iprop(∀ (_ : k.1 = S.term ∧ uint.Z S.commit < uint.Z k.2),
      ackAgree (GF := GF) γ S.base S.ents k.1 k.2)) hu $$ Haa
  ihave #Ha2 := Ha $$ %(⟨rfl, by (try simp only); omega⟩ :
    (S.term, i).1 = S.term ∧ uint.Z S.commit < uint.Z (S.term, i).2)
  iunfold ackAgree at Ha2
  icases Ha2 with ⟨%Hil, %X, #HX, %HXi⟩
  icases leadFull_wf γ S.term X $$ HX with ⟨%HXp, #HrX⟩
  have HXi' : plogTermAt base0 X i = plogTermAt base0 (fp ++ S.ents) i := by
    rw [full_term_at _ _ _ _ Hfull (by (try simp only); omega)]; exact HXi.2
  icases full_match γ X (fp ++ S.ents) i HXp.1 HwFull HXi.1 HXi' $$ HrX HrFull with %HXF
  icases commitJ_leadFull γ F X c rt S.term HwF HcL HrT $$ [$Htbl $HrF $Hcj $HX] with %HFX
  have HXlen : uint.Z ci ≤ X.length := by
    have := (plogTermAt_some_range _ _ _ _ (Option.get_mem HXi.1)).2
    unfold plogLastIndexZ at this; rw [base0_index] at this
    (try simp only at this); omega
  have h1 := HFX ci Hcic HXlen
  have h2 := HXF ci (by (try simp only); omega)
  exfalso
  apply HtS
  rw [← full_term_at _ _ _ _ Hfull (by omega), ← h2, h1, HtF]

/-- (2026-12-10) **Branch B without a term raise: no acknowledgement of the term above `ci`.** An
acknowledgement `(S.term, i)` above `S.commit` agrees with a full log `X` of `S.term`'s leader at `i`
(`ackAgree`), so through `i` (`full_match`); `X` holds the certified log through `c ≥ ci`
(`commitJ_leadFull`: its term `rt ≤ S.term`), so the old log would hold `(ci, t)`, which branch B
excludes. Opens the commit invariant's vote table. -/
theorem bootKeep_noAck (Em : CoPset) (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps)
    (F : List EntryM) (ci c rt t : w64) :
    ↑(raftLogN γ) ⊆ Em → uint.Z rt ≤ uint.Z S.term → PlogWf base0 F → uint.Z ci ≤ uint.Z c →
    uint.Z c ≤ F.length → plogTermAt base0 F ci = some t → plogTermAt S.base S.ents ci ≠ some t →
    uint.Z S.base.index' < uint.Z ci → uint.Z S.commit < uint.Z ci →
    ⊢ durPers (GF := GF) γ id S E -∗ logRecs γ base0 F -∗ commitIn γ F c rt ={Em}=∗
      ⌜∀ i : w64, (E.acks !! (S.term, i)).isSome → uint.Z i ≤ uint.Z ci⌝ := by
  intro HE HrT HwF Hcic HcL HtF HtS Hbi Hsc
  iintro #Hd #HrF #HcI
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hp, #HrS, -, #Hfp, -, -, -, #Haa, -, -, #Hinv, -, -, -⟩
  obtain ⟨-, -, -, -, Hfull, Hwf, -, -, -⟩ := Hp
  have HwFull := full_wf _ _ _ Hfull Hwf
  ihave #HrFull := logRecs_full γ S.base fp S.ents Hfull $$ Hfp HrS
  ihave #Hcj := commitIn_j γ F c rt $$ HcI
  ihave #Hli := raftCommitInv_log γ $$ Hinv
  unfold raftLogInv raftLogInvBody
  iinv Hli with ⟨%P, HP, Hjust, >Htbl, Hwt, Hpo⟩ Hclose
  icases bootKeep_pure (bootKeep_noAckCore γ S E F fp ci c rt t HrT HwF Hcic HcL HtF HtS Hbi Hsc
      Hfull HwFull) $$ [$Htbl $Haa $HrF $Hcj $HrFull] with ⟨⟨Htbl, -⟩, %Hall⟩
  imod Hclose $$ [HP Hjust Htbl Hwt Hpo] with -
  · inext
    iexists P
    iframe
  imodintro
  ipureintro; exact Hall

/-- (2026-12-10) **Branch B without a term raise: the campaign link of the new log.** The member's
record `F0` of its kept term `S.term`, a prefix of its old full log (`campLink`), is a prefix of the
committed prefix `F.take ci` when it stops before `ci`, as below; it cannot reach `ci` (the old log
would then hold `(ci, t)`). By the certificate of `F` (`commitJ`): the bootstrap log cannot be it (the
record starts with it, so reaches `ci`); a commit quorum of `S.term` is of its leader's full log,
which extends its campaign log: another node's (`noLead_other`), or `id`'s, which then extends `F0`;
a commit quorum of an earlier term is in every leader's campaign log (`lcMiss`: `F0` lacks it, else
it would reach `ci`). -/
theorem bootKeep_campLink (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps)
    (F : List EntryM) (ci c rt t : w64) :
    uint.Z rt ≤ uint.Z S.term → PlogWf base0 F → 0 < uint.Z ci → uint.Z ci ≤ uint.Z c →
    plogTermAt base0 F ci = some t → plogTermAt S.base S.ents ci ≠ some t →
    uint.Z S.base.index' ≤ uint.Z ci →
    ⊢ durPers (GF := GF) γ id S E -∗ durFrags γ id E -∗ logRecs γ base0 F -∗ commitIn γ F c rt -∗
      campLink γ id E.camps S.term (F.take (uint.Z ci).toNat) := by
  intro HrT HwF Hci0 Hcic HtF HtS Hbi
  iintro #Hd #Hfr #HrF #HcI
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hp, #HrS, -, #Hfp, -, -, -, -, -, -, -, -, #Hlk, -⟩
  obtain ⟨-, -, -, -, Hfull, Hwf, -, -, -⟩ := Hp
  have HwFull := full_wf _ _ _ Hfull Hwf
  ihave #HrFull := logRecs_full γ S.base fp S.ents Hfull $$ Hfp HrS
  have Hdiff : plogTermAt base0 (fp ++ S.ents) ci ≠ some t := by
    rw [full_term_at _ _ _ _ Hfull Hbi]; exact HtS
  cases hT : E.camps !! S.term with
  | none => iapply campLink_none γ id E.camps S.term _ hT
  | some x =>
  iunfold campLink at Hlk
  icases Hlk with (%Hpre | #HnL)
  rotate_left
  · unfold campLink; iright; iexact HnL
  have hF0 : x.1 <+: fp ++ S.ents := Hpre x.1 x.2 (by rw [hT])
  -- the record cannot reach `ci` with `t` there
  have HA : ∀ (G : List EntryM), x.1 <+: G → plogTermAt base0 G ci = some t →
      ¬ (plogTermAt base0 x.1 ci).isSome := by
    intro G hG hGt hs
    apply Hdiff
    rw [plogTermAt_prefix base0 x.1 _ ci hF0 hs, ← plogTermAt_prefix base0 x.1 G ci hG hs, hGt]
  -- the goal, from a prefix of the new log
  have Hgoal : x.1 <+: F.take (uint.Z ci).toNat →
      ∀ F0 k, E.camps !! S.term = some (F0, k) → F0 <+: F.take (uint.Z ci).toNat := by
    intro h F0 k hk; rw [hT] at hk; cases hk; exact h
  iunfold durFrags at Hfr
  icases Hfr with ⟨-, -, #Hfc, -⟩
  ihave #Hx := BigSepM.bigSepM_lookup (Φ := fun (t : w64) (x : List EntryM × w64) =>
    campFrag (GF := GF) γ id t x) hT $$ Hfc
  iunfold campFrag at Hx
  icases Hx with (#HxK | ⟨%Hxn, -⟩)
  rotate_left
  · unfold campLink; ileft; ipureintro
    exact Hgoal (by rw [Hxn]; exact List.nil_prefix)
  icases isCampK_ok γ id S.term x.1 x.2 $$ HxK with %Hcok
  have HwF0 : PlogWf base0 x.1 := Hcok.1
  have HF0take : (fp ++ S.ents).take x.1.length = x.1 := by
    rw [take_of_prefix hF0 (Nat.le_refl _)]; exact List.take_length
  ihave #HrF0 := logRecs_take γ (fp ++ S.ents) x.1.length $$ HrFull
  rw [HF0take]
  ihave #Hcj := commitIn_j γ F c rt $$ HcI
  iunfold commitJ at Hcj
  icases Hcj with (%Hb | ⟨%tc, %n, %G, #Hcq, %Hcn⟩)
  · -- the bootstrap log: the record starts with it, so reaches `ci`
    icases isCampK_boot γ id S.term x.1 x.2 $$ HxK with %Hbt
    icases logRecs_boot_take γ F HwF $$ HrF with %Htk0
    have HtR := plogTermAt_some_range _ _ _ _ HtF
    unfold plogLastIndexZ at HtR; rw [base0_index] at HtR
    have Hb1 := Hb.1
    have Htk := Htk0 (uint.Z ci).toNat (by omega) (by omega)
    have HbS : (plogTermAt base0 γ.reBoot ci).isSome := plogTermAt_in_range _ _ _
      ⟨by rw [base0_index]; omega, by unfold plogLastIndexZ; rw [base0_index]; omega⟩
    have Hbt' : plogTermAt base0 γ.reBoot ci = some t := by
      rw [← bootTermAt_take γ.reBoot (uint.Z ci).toNat ci (by omega), ← Htk,
        bootTermAt_take F _ ci (by omega), HtF]
    have Hx1 : plogTermAt base0 x.1 ci = some t := by
      rw [plogTermAt_prefix base0 _ x.1 ci Hbt.1 HbS, Hbt']
    exfalso
    exact HA x.1 (List.prefix_refl _) Hx1 (by rw [Hx1]; rfl)
  obtain ⟨Hcn, Htc, Hag⟩ := Hcn
  icases cq_base γ tc n G $$ Hcq with ⟨%HGn, #Hf⟩
  icases leadFull_wf γ tc G $$ Hf with ⟨%HGp, #HGr⟩
  have HGc : (plogTermAt base0 G c).isSome := full_term_at_some G c n (by rw [HGn]; rfl) Hcn
  icases full_match γ G F c HGp.1 HwF HGc Hag $$ HGr HrF with %HM
  have HGci : plogTermAt base0 G ci = some t := by rw [HM ci Hcic]; exact HtF
  by_cases Htc : uint.Z tc = uint.Z S.term
  · have HtcE : tc = S.term := uint_Z_inj.mp Htc
    subst HtcE
    icases leadFull_camp γ S.term G $$ Hf with ⟨%ldr, %F0', #Hl, #Hc0, %Hpre'⟩
    by_cases hld : ldr = id
    · subst hld
      iunfold isCamp at Hc0
      icases Hc0 with ⟨%k', #HcK'⟩
      icases isCampK_agree γ ldr S.term F0' x.1 k' x.2 $$ HcK' HxK with %Hag'
      obtain ⟨hF', -⟩ := Hag'
      subst hF'
      icases full_take_eq γ G F ci HGp.1 HwF (by rw [HGci]; rfl) (by rw [HGci, HtF]) $$ HGr HrF
        with %HGt
      unfold campLink; ileft; ipureintro
      apply Hgoal
      -- `F0' <+: G`, short of `ci`
      have Hlt : x.1.length ≤ (uint.Z ci).toNat := by
        refine Classical.byContradiction fun hge => ?_
        apply HA G Hpre' HGci
        apply plogTermAt_in_range
        rw [base0_index]; unfold plogLastIndexZ; rw [base0_index]; omega
      have h1 : G.take x.1.length = x.1 := by
        rw [take_of_prefix Hpre' (Nat.le_refl _)]; exact List.take_length
      rw [← HGt]
      have h2 : G.take x.1.length <+: G.take (uint.Z ci).toNat := List.take_prefix_take_left Hlt
      rwa [h1] at h2
    · unfold campLink; iright
      iapply noLead_other γ id ldr S.term hld $$ Hl
  · -- an earlier term: `F0` misses `tc`'s entry at `n`
    have Hlt : uint.Z tc < uint.Z S.term := by omega
    by_cases hn : plogTermAt base0 x.1 n = some tc
    · icases full_match γ G x.1 n HGp.1 HwF0 (by rw [HGn]; rfl) (by rw [HGn, hn]) $$ HGr HrF0
        with %HGx
      have hx : plogTermAt base0 x.1 ci = some t := by
        rw [← HGx ci (by omega), HGci]
      exfalso
      exact HA x.1 (List.prefix_refl _) hx (by rw [hx]; rfl)
    unfold campLink; iright
    iapply noLead_lcMiss γ id S.term
    unfold lcMiss
    iexists tc, n, G, x.1
    ihave #Hc := isCampK_camp γ id S.term x.1 x.2 $$ HxK
    iframe Hcq Hc HrF0
    ipureintro
    exact ⟨Hlt, hn⟩

/-- (keepfix (c) law 3, 2026-12-10) **Closing a campaign key of a vacant node, unarmed** (the crash
form of the boot law, `raftBootFixC.law`): `raft_vacant_close` over the unarmed slot (`raftIdSlot`),
which holds the slot's pieces outright (as `raft_vacant_mint` uses them), so needs no `notCrashed`. -/
theorem raft_slot_close (E : CoPset) (γ : RaftNames) (id : w64) (Ed : DurMaps) (T : w64) :
    ↑(raftN γ) ⊆ E → Ed.camps !! T = none →
    ⊢ raftIdSlot (GF := GF) γ id -∗ durShares γ id (1 : Qp).half Ed ={E}=∗
        raftIdSlot γ id ∗ durShares γ id (1 : Qp).half (Ed.add (.close T)) ∗ isCampNone γ id T := by
  intro HE Hfresh
  have HsE : (↑(slotN γ id) : CoPset) ⊆ E := fun p hp => HE p (slotN_raftN γ id p hp)
  iintro Hslot Hsh
  unfold raftIdSlot
  icases Hslot with ⟨%γs, %V, %g, %Hγs, %Hnz, Hv, Hlive, Hfree, #Hsinv, #Hci, #Hrci, Ht, Hw, Hl, Hq'⟩
  iunfold slotFree at Hfree
  icases Hfree with ⟨%n, Htl, #Hhd⟩
  iunfold slotTail at Htl
  icases Htl with ⟨%γs1, %Hγs1, Hfr⟩
  rw [Hγs] at Hγs1; cases Hγs1
  iunfold slotLive at Hlive
  icases Hlive with ⟨%γs2, %Hγs2, Hlv⟩
  rw [Hγs] at Hγs2; cases Hγs2
  imod slot_close E γ id γs V g n Ed T Hγs HsE Hfresh $$ Hsinv Hv Hlv Hfr Hhd Hsh
    with ⟨%HVE, Hv, Hlv, Hfr, Hsh, #Hcn⟩
  imodintro
  iframe Hsh Hcn
  iexists γs, Ed.add (.close T), g
  iframe Hv Ht Hw Hl Hq' Hsinv Hci Hrci
  isplitr; · ipureintro; exact Hγs
  isplitr; · ipureintro; exact Hnz
  isplitl [Hlv]; · unfold slotLive; iexists γs; iframe Hlv; ipureintro; exact Hγs
  unfold slotFree slotTail; iexists n; iframe Hhd; iexists γs; iframe Hfr; ipureintro; exact Hγs

end ghost

end EtcdGrove
end Perennial
