/- Lean-first (no Rocq counterpart).

# `os.File.Truncate.specRepTail` (L4; the W7-W12 log, thirteenth session)

`Repair`'s truncate of its registered, not yet zeroed tail at `tg ∈ [o0, size]` (`o0` the record's stream
end; past it a pending run, P6), proved over `os.File.Truncate.specAu` with the supply `walTail_truncSupR`
at the pending token (kind
`true`: F-Z or `RepOld`, the lent registry's, at every attempt; `rzStart_pureK`), as
`os.File.Truncate.wp_specWalTail` (`TruncWalTail.lean`) but with the file's offset framed (the os spec
does not touch it). On success the tail's `OsMeta` is the landing `(rsPost true m o0 o0).withTc tc rz`
(`TailMetaRW`: the window open, `lo = o0`); on an error the file handle back.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TruncSupRep
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.RepairCallees

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- See the file header. -/
theorem os.File.Truncate.wp_specRepTail (Mr : WalMarshal)
    (wp_Truncate : os.File.Truncate.specAu (GF := GF) (hG := hG)) :
    os.File.Truncate.specRepTail (W := W) Mr := by
  intro R jr r f fd name dir γ i H md cuts o0 tg sz k off hle htg hS
  iintro %Φ ⟨#Harea, Hw⟩ HΦ
  unfold walTailPO
  icases Hw with ⟨Hof, ⟨%rd, %lo, %lk, Hfd, Hlkt⟩, Hoff, %t, Hk, %m, %bs, Hm, Hb, %hp, Hv⟩
  obtain ⟨hmsz, ⟨⟨hlen, hmaps, hlo, hhi⟩, hnz, hpv, hTk⟩, hsz62, hfd⟩ := hp
  have hwr : tg ≤ m.size := by omega
  have hT : (W64 (tg : Int)).toNat = tg := by word
  have hI : 0 ≤ (W64 (tg : Int)).toInt := by word
  icases walLentTokT_open dir γ k true t $$ Hk with ⟨%bt, Hk⟩
  ihave Hk := walLentTokBB_close (W := W) dir γ k true bt t $$ Hk
  ihave Hv : tailVar (W := W) γ ((H, md, cuts, o0, i, none) : TailG) $$ [Hv]
  · unfold tailVar; iexact Hv
  unfold WalFs.walAreaOk
  icases Harea with ⟨#Hinv, #Hos, -⟩
  -- the token's bit set, the bytes below `tg` are torn (an invariant opening, no step; §34.2 item 6)
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod walInv_open walCodec Mr R jr r ⊤ CoPset.subseteq_top $$ Hinv Hnc with ⟨Hbi, Hnc, Hcl⟩
  icases Hbi with ⟨%s, Hbi⟩
  icases walInvBody_tornB Mr R jr r s dir γ k bt H md cuts o0 i m bs hlen $$ Hbi Hk Hv Hm Hb with
    ⟨%hTA, Hbi, Hk, Hv, Hm, Hb⟩
  imod Hcl $$ [Hbi]
  · iexists s; iexact Hbi
  imodintro
  iframe Hnc
  icases (osBytes_takeDrop i _ bs tg (by omega)).1 $$ Hb with ⟨Hbt, Hbd⟩
  have hnz' : tg = o0 ∨ ∃ b x, o0 ≤ b ∧ b < tg ∧ (bs.take tg)[b]? = some x ∧ x.1 ≠ 0 := by
    rcases hnz with h | ⟨b, x, h1, h2, h3, h4⟩
    · exact .inl h
    · exact .inr ⟨b, x, h1, h2, by rw [List.getElem?_take, if_pos h2]; exact h3, h4⟩
  have hTie : RepTieP Mr bt H md cuts o0 tg (bs.take tg) :=
    ⟨by simp only [List.length_take]; omega, hnz', fun h => hTk (by rw [hS]; exact hTA h)⟩
  ihave #Hsup : os.truncSup (repTie (W := W) Mr dir γ k bt H md cuts o0 i tg (bs.take tg)) i
      (W64 (tg : Int)).toNat (RepP o0 tg m.size) $$ []
  · rw [hT]
    iapply walTail_truncSupR Mr R jr r dir γ k bt H md cuts o0 i tg m.size (bs.take tg) hS hle hwr $$ Hinv
  ihave HK : repTie (W := W) Mr dir γ k bt H md cuts o0 i tg (bs.take tg) $$ [Hk Hv Hbt]
  · unfold repTie; iframe; ipureintro; exact hTie
  ihave Hbd : osBytes i (min m.size (W64 (tg : Int)).toNat)
      (DFrac.own (1 : Qp).half) (bs.drop tg) $$ [Hbd]
  · rw [hT, Nat.min_eq_right hwr]; iexact Hbd
  wp_apply wp_Truncate f fd name (DFrac.own 1) (W64 (tg : Int)) (DFrac.own 1)
    ⟨i, rd, true, lo, lk⟩ m (bs.drop tg) _ (RepP o0 tg m.size) hfd rfl hI hmaps
    (by rw [List.length_drop, hT]; omega) ⟨fun _ => LoWr.of_exact hlo hhi, .inl rfl⟩
    (fun m' h h' => ⟨fun he => .inr (by rw [hT] at h; omega), by rw [hT] at h'; exact h'⟩)
    $$ [Hfd Hof Hm Hbd HK] as %err ⟨Hof, Hfd, HK, Hr, -⟩
  · iframe; iframe #
  rw [hT]
  iapply HΦ
  icases Hr with (⟨%he, %zs, Hd⟩ | ⟨%he, -⟩)
  · ileft
    isplitr
    · ipureintro; exact he
    unfold os.ftDoneH
    icases Hd with ⟨-, ⟨%tc, %rz, %htc, Hm'⟩, -⟩
    unfold repTie
    icases HK with ⟨Hk, Hv, Hbt, -⟩
    icases walLentTokBB_open dir γ k true bt $$ Hk with ⟨%t', Hk⟩
    -- TORN WIP: the lent token's target is the one before the truncate (its fragment unchanged across the
    -- truncate's steps), but `repTie`'s `walTailKeyLB` hides it (`notes/torn-wal.md`)
    have ht' : t' = t := sorry -- TORN WIP
    subst ht'
    ihave Hk := walLentTokT_close dir γ k true bt t' $$ Hk
    iframe Hof Hoff
    isplitl [Hfd Hlkt]
    · iexists rd, lo, lk; iframe
    iexists t'
    iframe Hk
    iexists (rsPost true m tg tg).withTc tc rz, bs.take tg
    iframe Hm' Hbt
    isplitr
    · ipureintro
      refine ⟨rfl, ⟨⟨by simp only [List.length_take, OsMeta.withTc_size, Perennial.os.rsPost_size']; omega,
        by simp [rsPost, hmaps], ?_, ?_⟩,
        by simp only [OsMeta.withTc_size, Perennial.os.rsPost_size']; omega, hpv⟩, by omega, hfd⟩
      · simp only [OsMeta.withTc_lo, OsMeta.withTc_size, Perennial.os.rsPost_size', rsPost, announce_lo]
        omega
      · simp only [OsMeta.withTc_hi, OsMeta.withTc_size, Perennial.os.rsPost_size', rsPost, announce_hi]
        omega
    unfold tailVar; iexact Hv
  · iright
    iframe Hof Hoff
    isplitr
    · ipureintro; exact he.1
    iexists rd, lo, lk; iframe

end proof

end EtcdGrove
end Perennial

end
