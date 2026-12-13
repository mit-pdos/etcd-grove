/- Lean-first (no Rocq counterpart).

# The supply of `Repair`'s truncate at the end of the frames it read (P6, E4)

`Repair` truncates its registered tail (the pending token, kind `true`) at the decoder's last offset
(repair.go:86), `tg ∈ [wr, size]`: past the stream's end `wr` when the frames end in a pending run (entry
records no state record follows, since the torn-`Save` fix). `walTail_truncSupR` is `walTail_truncSup`
(`TruncSup.lean`) at that target:

* the caller's state property `P` says the size is the one `Repair` found or the target (the retries'
  states, `os.File.Truncate.specAu`), so `tg ≤ size` at every attempt; and, at `tg = wr`, `LoWr` (the
  F-Z start at `wr`, `rzStart_pureK`);
* the tie `repTie` is the key and the tail record's half, and, past `wr`, the caller's half of a nonzero
  byte of the run in `[wr, tg)` (the length word of its first frame): with F-Z (`TailZeros`) every byte
  from `wr` on is zero (`WalAbsD.zeroPast`), so F-Z and `tg > wr` cannot meet; the start from `RepOld` is
  `rzStart_pureRT`;
* the finish is `walTail_truncFin` at `tg`, the byte framed (`osAUnc_frameW`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TruncSup

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section au
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]

/-- **A resource framed into an `osAUnc`'s result** (coinduction). -/
theorem osAUnc_frameW {A : Type} (α : IProp GF) (β Q Q' : A → IProp GF) (Fr : IProp GF) :
    ⊢ □ (∀ o, Q o ∗ Fr -∗ Q' o) -∗ Fr -∗ osAUnc α β Q -∗ osAUnc α β Q' := by
  iintro #HQ HF Hau
  ihave HP : Fr ∗ osAUnc α β Q $$ [HF Hau]
  · isplitl [HF]
    · iexact HF
    · iexact Hau
  iapply osAUnc_coiter α β Q' iprop(Fr ∗ osAUnc α β Q) $$ [] HP
  iintro !> ⟨HF, Hau⟩
  ihave Hp := osAUnc_unfold α β Q $$ Hau
  unfold osAUncPre
  iintro Hnc
  imod Hp $$ Hnc with ⟨Hα, Hnc, Hcl⟩
  imodintro
  iframe Hα Hnc
  isplit
  · icases Hcl with ⟨Hcl, -⟩
    iintro Hα
    imod Hcl $$ Hα with Hau
    imodintro
    isplitl [HF]
    · iexact HF
    · iexact Hau
  · icases Hcl with ⟨-, Hcl⟩
    iintro %o Hb
    imod Hcl $$ %o Hb with HQo
    imodintro
    iapply HQ $$ [HQo HF]
    isplitl [HQo]
    · iexact HQo
    · iexact HF

/-- **A byte held at `b` is the byte a run from 0 has there.** -/
theorem osBytes_agree_at (i : Ino) (dq dq' : DFrac) (bs : List ByteG) (b : Nat) (x : ByteG)
    (hb : b < bs.length) :
    ⊢ (osBytes i 0 dq bs : IProp GF) -∗ osBytes i b dq' [x] -∗ ⌜bs[b]? = some x⌝ := by
  iintro Hbs Hx
  icases (osBytes_takeDrop i dq bs b (by omega)).1 $$ Hbs with ⟨-, Hbd⟩
  have e : bs.drop b = [bs[b]] ++ bs.drop (b + 1) := by
    rw [List.singleton_append, List.drop_eq_getElem_cons hb]
  rw [e]
  iunfold osBytes at Hbd
  icases (bytesG_append _ _ _ _ _ _).1 $$ Hbd with ⟨H1, -⟩
  ihave %hxx := osBytes_agree i dq dq' b [bs[b]] [x] rfl $$ [H1] [Hx]
  · unfold osBytes; iexact H1
  · iexact Hx
  simp only [List.cons.injEq, and_true] at hxx
  ipureintro; rw [List.getElem?_eq_getElem hb, hxx]

/-- **`Repair`'s fact on the bytes below `tg`** (§34.2 item 5 of `notes/axiom-review/w1-typebytes-design.md`):
their length, a nonzero byte in `[wr, tg)` past `wr` (the length word of the run's first frame), and, the
token's bit set (the directory torn), the reader from `wr` meets a `Type`-0 record in them. -/
def RepTieP (Mr : WalMarshal) (b : Bool) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat)
    (wr tg : Nat) (ys : List ByteG) : Prop :=
  ys.length = tg ∧ (tg = wr ∨ ∃ j x, wr ≤ j ∧ j < tg ∧ ys[j]? = some x ∧ x.1 ≠ 0) ∧
    (b = true → TornAt walCodec (ys.map (·.1)) wr (tailCrc Mr H md cuts))

/-- **`Repair`'s tie** (see the file header): the pending token with its bit `b`, the tail record's half,
and the caller's half of the bytes below `tg`, with `RepTieP`. -/
def repTie (Mr : WalMarshal) (dir : GoString) (γ : GName) (k : Nat) (b : Bool) (tl : List WalEnc.WalRec) (H : List (WalOpG WalEnt))
    (md : List w8) (cuts : List Nat) (wr : Nat) (i : Ino) (tg : Nat) (ys : List ByteG) : IProp GF :=
  iprop(walLentTokBT (W := W) dir γ k true b tl ∗ tailVar (W := W) γ ((H, md, cuts, wr, i, none) : TailG) ∗
    osBytes i 0 (DFrac.own (1 : Qp).half) ys ∗ ⌜RepTieP Mr b H md cuts wr tg ys⌝)

/-- **The token's bit set, the directory is bad: torn or a hard stop** (`TornReg`'s second half, over the bad
directories; F12 (D1), design C). -/
theorem walLentRes_tornB {tt : TornTag → GoString → Prop} (T : GMap GoString GName) (Ls : GMap GoString WalLay)
    (dir : GoString) (γ : GName) (k : Nat) (b : Bool) (tl : List WalEnc.WalRec) :
    ⊢ walLentTokBT (W := W) dir γ k true b tl -∗ walLentRes (W := W) T Ls tt -∗
      ⌜b = true → tt .torn dir ∨ tt .hard dir⌝ ∗ walLentTokBT (W := W) dir γ k true b tl ∗
        walLentRes (W := W) T Ls tt := by
  unfold walLentRes walTornRes
  iintro Hl ⟨%M, Ha, %HZ, %HI, ⟨%Tc, %Hc, %Cc, %S, Htc, %htc⟩, Hpr, Hm⟩
  icases walLentTok_lookup M dir γ k true b tl $$ Ha Hl with %hM
  isplitr
  · ipureintro
    rintro rfl
    exact ((htc.1 dir).1 ((htc.2.2.1 dir).2 γ k tl hM)).imp (htc.2.1 dir) (htc.2.2.2.2.1 dir)
  iframe Hl
  iexists M
  iframe Ha Hpr Hm
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HI
  iexists Tc, Hc, Cc, S
  iframe Htc
  ipureintro; exact htc

/-- **The token's bit set, the registered tail's bytes are torn** (§34.2 item 6, read-only): from the
invariant's contents, the raw token, the tail record's half and the caller's halves of the tail's
metadata and bytes, the reader from the stream's end meets a `Type`-0 record in those bytes
(`TornReg`, `tornIn`'s `TornHandle`, the halves' agreement). -/
theorem walInvBody_tornB (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) (s : AbsDiskState)
    (dir : GoString) (γ : GName) (k : Nat) (b : Bool) (tl : List WalEnc.WalRec) (H : List (WalOpG WalEnt)) (md : List w8)
    (cuts : List Nat) (wr : Nat) (i : Ino) (m : OsMeta) (bs : List ByteG) (hbl : bs.length = m.size) :
    ⊢ walInvBody (W := W) walCodec Mr R jr r s -∗ walLentTokBT (W := W) dir γ k true b tl -∗
      tailVar (W := W) γ ((H, md, cuts, wr, i, none) : TailG) -∗
      osMeta i (DFrac.own (1 : Qp).half) m -∗ osBytes i 0 (DFrac.own (1 : Qp).half) bs -∗
      ⌜b = true → TornAt walCodec (bs.map (·.1)) (tailStream Mr H md cuts).length (tailCrc Mr H md cuts) ∨
        HardRd walCodec (bs.map (·.1)) (tailStream Mr H md cuts).length (tailCrc Mr H md cuts)⌝ ∗
      walInvBody (W := W) walCodec Mr R jr r s ∗ walLentTokBT (W := W) dir γ k true b tl ∗
      tailVar (W := W) γ ((H, md, cuts, wr, i, none) : TailG) ∗
      osMeta i (DFrac.own (1 : Qp).half) m ∗ osBytes i 0 (DFrac.own (1 : Qp).half) bs := by
  letI := walAllG (W := W)
  unfold tailVar
  iintro Hb Hk Hv Hm Hbs
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, %Har, Hcl, Hn, Hlays, %HW, %HWC, HCR, Htl, Hrest⟩
  unfold walTailsRes
  icases Htl with ⟨%T, HTa, %HTo, %HTi, HTm, HL⟩
  icases walLentRes_tornB T Ls dir γ k b tl $$ Hk HL with ⟨%htt, Hk, HL⟩
  ihave Hk : walTailKeyLB (W := W) dir γ (some (k, true, tl)) b $$ [Hk]
  · rw [walTailKeyLB_true]; iexact Hk
  icases walTailKeyLB_lookup T Ls dir γ (some (k, true, tl)) b $$ HTa HL Hk with ⟨%HTk, HTa, HL, Hk⟩
  obtain ⟨HT, -, -⟩ := HTk
  ihave ⟨Hent, HTm⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (γ : GName) =>
    iprop(∃ (d : WalDur) (lay : WalLay) (g : SegG),
      ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs.getLast? = some g ∧ TailZ0 lay ∧
        TailBound walCodec Mr d lay⌝ ∗
      ghostVar γ (1 : Qp).half (tailG d lay g.ino (F !! g.ino)))) HT).1 $$ HTm
  icases Hent with ⟨%d, %lay, %g0, %hp, Hv'⟩
  obtain ⟨hd, hl, hg, hZ0, hB⟩ := hp
  icases ghostVar_agree _ _ _ _ _ $$ Hv Hv' with %Htg
  have htg := Htg
  simp only [tailG, Prod.mk.injEq] at htg
  obtain ⟨hH, hmd, hcuts, hwr, hino, hF⟩ := htg
  obtain ⟨lay1, nm, hj, hl1, hA, hjr, hnm, hc, habs, hcr⟩ := HW.1 dir d hd
  rw [hl] at hl1; cases hl1
  have hg0m : g0 ∈ lay.segs := List.mem_of_getLast? hg
  have hsz := (habs.metas g0 hg0m).1
  obtain ⟨pre, hs⟩ := List.getLast?_eq_some_iff.1 hg
  icases (laysResF_del F Ls dir lay hl).1 $$ Hlays with ⟨Hsegs, Hlrest⟩
  rw [hs]
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hsegs with ⟨Hpre, Hlast⟩
  icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).1 $$ Hlast with Hlast
  have eseg : segResF (GF := GF) F g0 = iprop(osMeta g0.ino (DFrac.own (1 : Qp).half) g0.om ∗
      osBytes g0.ino 0 (DFrac.own (1 : Qp).half) g0.bs) := by
    unfold segResF segRes; rw [← hF]
  rw [eseg]
  icases Hlast with ⟨Hm2, Hb2⟩
  subst hino
  icases osMeta_agree2 _ _ _ _ _ $$ Hm2 Hm with %hmm
  subst hmm
  icases osBytes_agree g0.ino _ _ 0 g0.bs bs (by omega) $$ Hb2 Hbs with %hbb
  subst hbb
  isplitr
  · ipureintro
    intro hb
    subst hH hmd hcuts
    unfold tailCrc
    rw [tailStream_eq, show histN d.H = histM d by rw [histM]]
    rcases htt hb with ht | ht
    · obtain ⟨d', la, h1, h2, h3, h4⟩ := ht
      rw [hd] at h1; cases h1
      rw [hl] at h2; cases h2
      have h5 := h4.full g0 hg
      rw [h3.1] at h5
      exact .inl h5
    · obtain ⟨d', la, h1, h2, h3, -, h4⟩ := ht
      rw [hd] at h1; cases h1
      rw [hl] at h2; cases h2
      have h5 := h4 g0 hg
      rw [h3.1] at h5
      exact .inr h5
  ihave Hk : walLentTokBT (W := W) dir γ k true b tl $$ [Hk]
  · rw [walTailKeyLB_true]; iexact Hk
  iframe Hk Hv Hm Hbs
  iexists Ls, cl, n, F
  iframe Hg Hcl Hn HCR Hrest
  isplitr
  · ipureintro; exact Har
  isplitl [Hpre Hm2 Hb2 Hlrest]
  · iapply (laysResF_del F Ls dir lay hl).2
    iframe Hlrest
    rw [hs]
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
    iframe Hpre
    iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).2
    rw [eseg]
    iframe
  isplitr
  · ipureintro; exact HW
  isplitr
  · ipureintro; exact HWC
  iexists T
  iframe HTa HL
  isplitr
  · ipureintro; exact HTo
  isplitr
  · ipureintro; exact HTi
  iapply (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (γ : GName) =>
    iprop(∃ (d : WalDur) (lay : WalLay) (g : SegG),
      ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs.getLast? = some g ∧ TailZ0 lay ∧
        TailBound walCodec Mr d lay⌝ ∗
      ghostVar γ (1 : Qp).half (tailG d lay g.ino (F !! g.ino)))) HT).2
  iframe HTm
  iexists d, lay, g0
  iframe Hv'
  ipureintro; exact ⟨hd, hl, hg, hZ0, hB⟩

/-- **`Repair`'s state property**: the size it found (`S0`) or the target, and `LoWr` at `tg = wr`. -/
def RepP (wr tg S0 : Nat) (m : OsMeta) : Prop :=
  (tg = wr → LoWr m wr) ∧ (m.size = S0 ∨ m.size = tg)

/-- The caller's part of the start's update (`truncStartP` with `repTie`). -/
def truncStartPR (Mr : WalMarshal) (dir : GoString) (γ : GName) (k : Nat) (b : Bool) (tl : List WalEnc.WalRec) (H : List (WalOpG WalEnt))
    (md : List w8) (cuts : List Nat) (wr : Nat) (i : Ino) (tg : Nat) (ys : List ByteG) (m0 : OsMeta)
    (xs0 : List ByteG) : IProp GF :=
  iprop(repTie (W := W) Mr dir γ k b tl H md cuts wr i tg ys ∗
    osMeta i (DFrac.own (1 : Qp).half) m0 ∗ osBytes i (min m0.size tg) (DFrac.own (1 : Qp).half) xs0)

/-- **The supply of `Repair`'s truncate at `tg ∈ [wr, S0]`** (see the file header). -/
theorem walTail_truncSupR (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) (dir : GoString)
    (γ : GName) (k : Nat) (b : Bool) (tl : List WalEnc.WalRec) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (wr : Nat)
    (i : Ino) (tg S0 : Nat) (ys : List ByteG)
    (hS : wr = (tailStream Mr H md cuts).length) (hwt : wr ≤ tg) (htS : tg ≤ S0) :
    ⊢ walInv (W := W) walCodec Mr R jr r -∗
      os.truncSup (repTie (W := W) Mr dir γ k b tl H md cuts wr i tg ys) i tg (RepP wr tg S0) := by
  iintro #Hinv
  unfold os.truncSup
  iintro !> %m0 %xs0 %hxs0 %hP0 HK Hm Hbx
  unfold os.truncAuW
  ihave HP : truncStartPR (W := W) Mr dir γ k b tl H md cuts wr i tg ys m0 xs0 $$ [HK Hm Hbx]
  · unfold truncStartPR; iframe
  iapply osAUnc_coiter _ _ _ (truncStartPR (W := W) Mr dir γ k b tl H md cuts wr i tg ys m0 xs0) $$ [] HP
  iintro !> HP
  unfold osAUncPre
  iintro Hnc
  imod walInv_open walCodec Mr R jr r osAuMask walN_sub_au $$ Hinv Hnc with ⟨Hb, Hnc, Hcl⟩
  rw [show osAuMask \ (↑walN : CoPset) = walAuMask from rfl]
  icases Hb with ⟨%s, Hb⟩
  unfold truncStartPR repTie
  icases HP with ⟨⟨Hk, Hv, HY, %hY⟩, Hm, Hbx⟩
  ihave Hk : walTailKeyLB (W := W) dir γ (some (k, true, tl)) b $$ [Hk]
  · rw [walTailKeyLB_true]; iexact Hk
  icases walInvBody_tailW walCodec Mr R jr r s dir γ (some (k, true, tl)) b _ m0 $$ Hb Hk Hv [Hm] with
    ⟨%Ls, %cl, %nn, %F, %d, %lay, %pre, %g0, %hp, Hseg, Hk, Hv, Hv', Hm, Hclose⟩
  · dsimp only [tailHeld]; iexact Hm
  dsimp only [tailHeld]
  obtain ⟨hd, hl, hs, htg0, hW, ⟨ents, habs⟩, hcut0, hZ, hB, -⟩ := hp
  have htgv := htg0
  simp only [tailG, Prod.mk.injEq] at htgv
  obtain ⟨hH, hmd, hcuts, hwrl, hino, hF⟩ := htgv
  ihave Hv' : tailVar (W := W) γ (tailG d lay g0.ino (F !! g0.ino)) $$ [Hv']
  · rw [← htg0]; iexact Hv'
  have eseg : segResF (GF := GF) F g0 = iprop(osMeta g0.ino (DFrac.own (1 : Qp).half) g0.om ∗
      osBytes g0.ino 0 (DFrac.own (1 : Qp).half) g0.bs) := by
    unfold segResF segRes; rw [← hF]
  rw [eseg]
  icases Hseg with ⟨Hm2, Hb2⟩
  subst hino
  icases osMeta_agree2 _ _ _ _ _ $$ Hm2 Hm with %hmm
  subst hmm
  have hg0m : g0 ∈ lay.segs := by rw [hs]; simp
  have hg0l : lay.segs.getLast? = some g0 := by rw [hs]; simp
  obtain ⟨hsz, -, -, hhi0, -⟩ := habs.metas g0 hg0m
  obtain ⟨hso, -, -, hwb, -⟩ := habs.lastWin g0 hg0l
  have hso0 := walAbsD_so_pos habs
  have htg : tg ≤ g0.om.size := by rcases hP0.2 with h | h <;> omega
  have hmin : min g0.om.size tg = tg := Nat.min_eq_right htg
  have hwrl' : lay.wr = wr := hwrl.symm
  icases (osBytes_takeDrop g0.ino _ g0.bs (min g0.om.size tg) (by omega)).1 $$ Hb2 with ⟨Hbt, Hbd⟩
  -- the caller's bytes below `tg` are the invariant's
  icases osBytes_agree g0.ino _ _ 0 (g0.bs.take (min g0.om.size tg)) ys
    (by rw [List.length_take, hY.1]; omega) $$ Hbt HY with %hys
  rw [hmin] at hys
  -- F-Z past `wr` and a nonzero byte of the run there cannot meet
  have hZR : tg = wr ∨ ¬ TailZeros lay := by
    rcases hY.2.1 with he | ⟨j, x, h1, h2, h3, h4⟩
    · exact .inl he
    · right
      intro hZ0
      have hgb : g0.bs[j]? = some x := by
        rw [← hys, List.getElem?_take, if_pos h2] at h3; exact h3
      exact h4 (habs.zeroPast g0 hg0l hZ0 j x (by rw [hwrl']; exact h1) hgb)
  icases osBytes_agree g0.ino _ _ (min g0.om.size tg) (g0.bs.drop (min g0.om.size tg)) xs0
    (by rw [List.length_drop, hxs0]; omega) $$ Hbd Hbx with %hxx
  subst hxx
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ walAuMask from
    Std.LawfulSet.empty_subset)) with Hcl'
  imodintro
  isplitl [Hm Hm2 Hbd Hbx]
  · isplitl [Hm Hm2]
    · iapply (osMeta_halves _ _).2; iframe
    · iapply (osBytes_halves _ _ _).2; iframe
  iframe Hnc
  isplit
  · -- abort
    iintro ⟨HmA, HbA⟩
    imod Hcl'
    icases (osMeta_halves _ _).1 $$ HmA with ⟨Hm1, Hm2⟩
    icases (osBytes_halves _ _ _).1 $$ HbA with ⟨Hb1, Hb2⟩
    ihave Hseg : segResF F g0 $$ [Hm2 Hbt Hb2]
    · rw [eseg]
      iframe Hm2
      iapply (osBytes_takeDrop g0.ino _ g0.bs (min g0.om.size tg) (by omega)).2
      iframe
    ihave Hb := walInvBody_tailW_same walCodec Mr R jr r s dir γ Ls cl nn F d lay pre g0 hW hl hs
      (some (k, true, tl)) hZ.rk b $$ Hclose Hseg Hv'
    imod Hcl $$ [Hb]
    · iexists s; iexact Hb
    imodintro
    rw [walTailKeyLB_true]
    iframe
    ipureintro; exact hY
  · iintro %tn Hβ
    rcases tn with ⟨t, n⟩
    dsimp only
    icases Hβ with ⟨Htok, %hn⟩
    imod Hcl'
    have hS' : (segStream walCodec Mr d lay.cuts lay.cuts.length).length = lay.wr := by
      rw [hwrl', hS, hH, hmd, hcuts, tailStream_eq]
    have hRK : TailZeros lay ∨ RepOld lay := (hZ : TailZ0 lay ∧ (TailZeros lay ∨ RepOld lay)).2
    obtain ⟨hW', hDK', hR'⟩ : WalsOk walCodec Mr R jr s
        (<[dir := tailLay lay pre (rzSeg g0 true tg n) lay.wr]> Ls) cl nn ∧
        (∀ K c, DirKeysOk walCodec Mr jr s Ls cl nn K c →
          DirKeysOk walCodec Mr jr s (<[dir := tailLay lay pre (rzSeg g0 true tg n) lay.wr]> Ls) cl nn K c) ∧
        TailRK (some (k, true, tl)) (tailLay lay pre (rzSeg g0 true tg n) lay.wr) := by
      rcases hRK with hZ0 | hR0
      · rcases hZR with he | hnZ
        · subst he
          have hlo : ¬ SegExact g0 → g0.om.lo ≤ lay.wr := fun hx => by
            rcases hP0.1 rfl with h | h
            · exact absurd (SegExact.of_os hsz h) hx
            · rw [hwrl']; exact h
          rw [← hwrl']
          exact rzStart_pureK walCodec_ok hW hd hl hs ⟨ents, habs⟩ hcut0 hZ hS' hB hn.1 hn.2 hlo
        · exact absurd hZ0 hnZ
      · obtain ⟨h1, h2, h3⟩ := rzStart_pureRT walCodec_ok hW hd hl hs ⟨ents, habs⟩ hcut0 hR0 hS' hn.1 hn.2
          (by rw [hwrl']; exact hwt) htg
        exact ⟨h1, h2, Or.inr h3⟩
    rw [hwrl'] at hW' hDK' hR'
    have hFi : ∀ i, i ≠ g0.ino →
        (<[g0.ino := (⟨t, 0, [], n, g0.om, g0.bs, some (true, tg)⟩ : SegFl)]> F) !! i = F !! i :=
      fun i hi => GMap.lookup_insert_ne _ _ (Ne.symm hi)
    have hFg : (<[g0.ino := (⟨t, 0, [], n, g0.om, g0.bs, some (true, tg)⟩ : SegFl)]> F) !! g0.ino =
        some ⟨t, 0, [], n, g0.om, g0.bs, some (true, tg)⟩ := GMap.lookup_insert _ _ _
    have etg : tailG d (tailLay lay pre (rzSeg g0 true tg n) wr) (rzSeg g0 true tg n).ino
        ((<[g0.ino := (⟨t, 0, [], n, g0.om, g0.bs, some (true, tg)⟩ : SegFl)]> F) !! (rzSeg g0 true tg n).ino) =
        ((H, md, cuts, wr, g0.ino, some ⟨t, 0, [], n, g0.om, g0.bs, some (true, tg)⟩) : TailG) := by
      rw [show (rzSeg g0 true tg n).ino = g0.ino from rfl, hFg]; simp [tailG, tailLay, hH, hmd, hcuts]
    imod tailVar_upd γ _ _ (tailG d (tailLay lay pre (rzSeg g0 true tg n) wr) (rzSeg g0 true tg n).ino
      ((<[g0.ino := (⟨t, 0, [], n, g0.om, g0.bs, some (true, tg)⟩ : SegFl)]> F) !! (rzSeg g0 true tg n).ino))
      $$ Hv Hv' with ⟨Hv, Hv'⟩
    ihave Hb := Hclose $$ %(rzSeg g0 true tg n) %wr
      %(<[g0.ino := (⟨t, 0, [], n, g0.om, g0.bs, some (true, tg)⟩ : SegFl)]> F) [] [Htok Hbt] Hv'
    · ipureintro
      refine ⟨rfl, rfl, hFi, Or.inl hwrl'.symm, hW', hDK', hR', fun _ _ _ hb ht hTH g hg => ?_,
        fun _ _ _ _ _ _ hHH g hg => ?_⟩
      · -- the handle below `lo`: the announce lowers `lo` to `min lo tg`; below `tg` the run is torn (`RepTieP`)
        simp only [tailLay, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq] at hg
        subst hg
        have hlo : (rzSeg g0 true tg n).om.lo = min g0.om.lo tg := rfl
        rw [hlo, List.map_take, rzSeg_vals]
        by_cases hle : g0.om.lo ≤ tg
        · rw [Nat.min_eq_left hle, ← List.map_take]
          exact hTH g0 hg0l
        · rw [Nat.min_eq_right (by omega), ← List.map_take, hys]
          have e1 : (tailLay lay pre (rzSeg g0 true tg n) wr).z0 = wr := by
            simp only [tailLay]; rw [ht.1, hS', hwrl']
          have e2 : chainEnd walCodec 0#32 (recsOfSegs walCodec Mr d.metadata
              (segsOf (histM d) (tailLay lay pre (rzSeg g0 true tg n) wr).cuts)) = tailCrc Mr H md cuts := by
            simp only [tailLay, tailCrc, histM, hH, hmd, hcuts]
          rw [e1, e2]
          exact hY.2.2 hb
      · simp only [tailLay, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq] at hg
        subst hg
        unfold HardRd
        rw [rzSeg_vals]
        exact hHH g0 hg0l
    · unfold segResF
      rw [show (rzSeg g0 true tg n).ino = g0.ino from rfl, hFg]
      dsimp only
      iframe
      ipureintro
      exact rzSeg_ok hsz.symm hcut0 (by omega)
    imod Hcl $$ [Hb]
    · iexists s; iexact Hb
    imodintro
    rw [etg]
    ihave Hfin := walTail_truncFin Mr R jr r dir γ (some (k, true, tl)) b H md cuts wr tg g0.ino t n g0.om g0.bs
      $$ Hinv [Hk Hv]
    · unfold truncFinP
      iframe
      ipureintro
      refine ⟨by omega, htg, hwt, fun _ _ _ hb => ⟨hS, ?_⟩⟩
      rw [hys]; exact hY.2.2 hb
    iapply osAUnc_frameW _ _ _ _ _ $$ [] HY Hfin
    iintro !> %e ⟨⟨Ho, Hk, Hv⟩, HY⟩
    rw [walTailKeyLB_true]
    iframe
    ipureintro; exact hY

end au

end WalFs
end EtcdGrove
end Perennial

end
