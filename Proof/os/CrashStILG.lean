/-
The proof of `Spec/os/CrashStILG.lean`, the growing `WriteAt` of a file in a `csInvIR` (B7, bbolt's
crash-mode `DB.init`): `os.File.WriteAt.wp_proofCrashG`'s loop (`Proof/os/CrashStSpec.lean`, repeated: that module is a proof) over the generic
steps, its `pwrite` end read under `FsNoErr` (`wp_osPWriteFinish_gN`: errno 0, as
`wp_osPWriteFinish_L`'s), so every error arm witnesses `¬ FsNoErr` (`os.File.WriteAt.wp_proofCrashGN`); the
caller's part as `csOwnIL` and its half of every byte (`csOwnI_split`), `csInvIR`'s accessor
`csI_accR`. (`wp_osPWriteFinish_gN` and `wp_proofCrashGN` repeat `wp_osPWriteFinish_g` and `wp_crashG` with
the errno fact: a cleanup could derive the latter from the former.) Lean-first (no Rocq counterpart).
-/
module

public import Spec.os.CrashStILG
public import Proof.os.ErrorOk
public import Proof.os.IgnoringEINTR
public import Proof.os.ForLoeb
public import Spec.os.CrashSt
public import Spec.os.CrashStI
public import Proof.os.CrashStIOps
public import Perennial.Golang.Theory.Plain
public import Proof.os.CrashStIL
public import Proof.os.CrashStIR

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext]
  [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]

/-- `wp_osPWriteFinish_g` (`Proof/os/CrashStOps.lean`) with an errno only if the file system can fail
(`¬ FsNoErr`, as `wp_osPWriteFinish_L`'s), the write's offset below `maxBytes`. -/
theorem wp_osPWriteFinish_gN (t : Nat) (p : Ino) (off : Nat) (data : List w8) (n : Nat)
    (N : Namespace) (I : IProp GF) [Persistent I] (Tok : CSt → IProp GF) (Ok : CSt → Prop)
    (hacc : CsAcc (L := L) N I Tok Ok p) (m : OsMeta) (bs : List ByteG)
    (fa fb : Nat) (hN : ↑osN ⊆ (⊤ : CoPset) \ ↑N) (hmax : off < maxBytes)
    (hok : ∀ k (zs : List Cands), k ≤ data.length → off ≤ m.size →
      zs.length = pwSize m.size off k - m.size → ZsOk m zs →
      Ok ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩)
    (Φ : val → IProp GF) :
    ⊢ osInv (L := L) -∗ I -∗
      csOwnG (L := L) Tok p ⟨m, bs, fa, fb, .write t off data n⟩ -∗
      (∀ (k : Nat) (e : w64) (zs : List Cands),
        ⌜k ≤ data.length ∧ ((k = data.length ∨ 0 < k) ∧ e = 0 ∨ e ≠ 0) ∧ off ≤ m.size ∧
          zs.length = pwSize m.size off k - m.size ∧ ZsOk m zs ∧ (e ≠ 0 → ¬ FsNoErr)⌝ -∗
        csOwnG (L := L) Tok p ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb,
          .idle⟩ -∗
        mcells (L := L) m.maps (cfLo m off) (off + data.length)
          (pwCell m.size off data k (cfRange m bs off data.length)) -∗
        Φ (PairV (#(W64 k)) (#e))) -∗
      WP (ExternalOp fsExt.name "PWriteFinish" (Val (osTokV t))) {{ Φ }} := by
  iintro #Hos #Hinv Hown HΦ
  icases (csOwnG_busy _ _ _ (by simp)).1 $$ Hown with ⟨Hv, Hb1, %Hwf⟩
  obtain ⟨hl, hab, hfb, hfz⟩ := Hwf
  dsimp only at hl hab hfb hfz
  iapply (wp_post_condS FsNoErr iprop(I ∗ Tok ⟨m, bs, fa, fb, .write t off data n⟩)
    (fun r => ∃ r0, r = PairV r0 (#(0 : w64))) _ (fun hno => by
      obtain ⟨Sio, hi, h1, -, -⟩ := hno
      haveI := h1
      iintro HW Hwp
      iapply wp_ext_postS "PWriteFinish" (osTokV t) (by simp [val.isPanic]) _ _
        (pwTok_inflight t p off data m (cfRange m bs off data.length) n) _
        stallLoop (fun h st g e' h' st' g' ⟨c, hc, hk⟩ hs => pwFinish_noErr (Sio := Sio) hi t c off data hmax
          h st g e' h' st' g' ⟨hc, hk⟩ hs) _ (wp_stallLoop _) _ _ $$ [HW] Hwp
      iapply csAcc_peek N I Tok Ok p hacc ⟨m, bs, fa, fb, .write t off data n⟩
        (pwTok (L := L) t p off data m (cfRange m bs off data.length) n)
        (invBytes (L := L) p ⟨m, bs, fa, fb, .write t off data n⟩) .rfl $$ HW)) $$ [Hv]
  · iframe Hinv Hv
  iintro ⟨-, Hv⟩
  iapply wp_osPWriteFinishK true t p off data m (cfRange m bs off data.length) n hN $$ Hos
  iintro Hnc
  imod hacc ⊤ _ (show ↑N ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv Hv with ⟨Hr, %Hok', Hclose⟩
  have hcut : m.cut = none := Hok'.2
  dsimp only [invResS, metaRes]
  icases Hr with ⟨Ht, Hb2⟩
  unfold pwTok
  icases Ht with ⟨Ht, %hpw⟩
  obtain ⟨hgap, hd, hxl⟩ := id hpw
  have hlo : cfLo m off = off := Nat.min_eq_left hgap
  imodintro
  iframe Hnc
  isplitl [Ht]
  · iframe Ht; ipureintro; exact hpw
  isplit
  · -- the stall: the invariant closed again, unchanged
    iintro Ht
    imod Hclose $$ %(⟨m, bs, fa, fb, .write t off data n⟩ : CSt) %Hok' [Ht Hb2] with -
    · dsimp only [invResS, metaRes]; isplitl [Ht]
      · iexact Ht
      · iexact Hb2
    imodintro; itrivial
  iintro %k %e %zs %hke %hzt %- Hm Hrg Hc
  have hk := hke.1
  icases (osMeta_halves _ _).1 $$ Hm with ⟨Hm1, Hm2⟩
  icases (osBytes_halves _ _ _).1 $$ Hrg with ⟨Hr1, Hr2⟩
  ihave Hr1 := (show osBytes (L := L) p off (DFrac.own (1 : Qp).half)
      (pwBytes m.size off data k n (cfRange m bs off data.length) zs) ⊢
      osBytes (L := L) p (cfLo m off) (DFrac.own (1 : Qp).half)
      (pwBytes m.size off data k n (cfRange m bs off data.length) zs) by rw [hlo]) $$ Hr1
  ihave Hr2 := (show osBytes (L := L) p off (DFrac.own (1 : Qp).half)
      (pwBytes m.size off data k n (cfRange m bs off data.length) zs) ⊢
      osBytes (L := L) p (cfLo m off) (DFrac.own (1 : Qp).half)
      (pwBytes m.size off data k n (cfRange m bs off data.length) zs) by rw [hlo]) $$ Hr2
  have hlo2 : fb ≤ off → fb ≤ cfLo m off := fun h => by unfold cfLo; omega
  have hout : ∀ j, (j < cfLo m off ∨ cfHi m off data.length ≤ j) →
      CSt.taken ⟨m, bs, fa, fb, .write t off data n⟩ j = false := fun j hj =>
    CSt.taken_out _ j (fun t' o d' n' h => by cases h; omega)
  have hpl : cfLo m off + (pwBytes m.size off data k n (cfRange m bs off data.length) zs).length ≤
      off + data.length := by
    rw [pwBytes_length]; unfold cfLo; omega
  ihave Hb2 := (show invBytes (L := L) p ⟨m, bs, fa, fb, .write t off data n⟩ ⊢
      cBytes (L := L) p (CSt.frac ⟨m, bs, fa, fb, .write t off data n⟩)
      (fun j => !CSt.taken ⟨m, bs, fa, fb, .write t off data n⟩ j) 0 bs from .rfl) $$ Hb2
  ihave Hb2 := cBytes_fin (L := L) p (CSt.frac ⟨m, bs, fa, fb, .write t off data n⟩)
    (CSt.frac ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩)
    (fun j => !CSt.taken ⟨m, bs, fa, fb, .write t off data n⟩ j)
    (fun j => !CSt.taken ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩ j)
    (DFrac.own (1 : Qp).half) m bs off data k n zs hl
    (fun j hj => ⟨by rw [hout j (.inl hj)]; rfl, fun _ => rfl⟩)
    (fun j hj => ⟨by rw [hout j (.inr hj)]; rfl, fun _ => rfl⟩)
    (fun j h1 h2 => by rw [CSt.taken_in _ j t off data n rfl h1 h2]; rfl)
    (fun j h1 h2 => ⟨rfl, CSt.frac_out _ _ (by dsimp only; have := hlo2; omega)⟩) $$ [Hb2 Hr2]
  · iframe
  ihave Hb2 := (show cBytes (L := L) p
      (CSt.frac ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩)
      (fun j => !CSt.taken ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩ j) 0
      (finBytes m bs off data k n zs) ⊢
      invBytes (L := L) p ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩
      from .rfl) $$ Hb2
  ihave Hb1 := (show thrBytes (L := L) p ⟨m, bs, fa, fb, .write t off data n⟩ ⊢
      cBytes (L := L) p (fun _ => DFrac.own (1 : Qp).half)
      (fun j => !CSt.taken ⟨m, bs, fa, fb, .write t off data n⟩ j &&
        !CSt.frozen ⟨m, bs, fa, fb, .write t off data n⟩ j) 0 bs from .rfl) $$ Hb1
  ihave Hb1 := cBytes_fin (L := L) p (fun _ => DFrac.own (1 : Qp).half) (fun _ => DFrac.own (1 : Qp).half)
    (fun j => !CSt.taken ⟨m, bs, fa, fb, .write t off data n⟩ j &&
      !CSt.frozen ⟨m, bs, fa, fb, .write t off data n⟩ j)
    (fun j => !CSt.taken ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩ j &&
      !CSt.frozen ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩ j)
    (DFrac.own (1 : Qp).half) m bs off data k n zs hl
    (fun j hj => ⟨by rw [hout j (.inl hj)]; rfl, fun _ => rfl⟩)
    (fun j hj => ⟨by rw [hout j (.inr hj)]; rfl, fun _ => rfl⟩)
    (fun j h1 h2 => by rw [CSt.taken_in _ j t off data n rfl h1 h2]; rfl)
    (fun j h1 h2 => ⟨by rw [CSt.frozen_out _ _ (by dsimp only; have := hlo2; omega)]; rfl,
      rfl⟩) $$ [Hb1 Hr1]
  · iframe
  ihave Hb1 := (show cBytes (L := L) p (fun _ => DFrac.own (1 : Qp).half)
      (fun j => !CSt.taken ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩ j &&
        !CSt.frozen ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩ j) 0
      (finBytes m bs off data k n zs) ⊢
      thrBytes (L := L) p ⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩
      from .rfl) $$ Hb1
  imod Hclose $$ %(⟨pwPostK true m off data k n, finBytes m bs off data k n zs, fa, fb, .idle⟩ : CSt)
    %(And.intro (hok k zs hk hgap hke.2.2.1 hzt) (by simp [hcut, OsMeta.announce, pwPostK, pwPost])) [Hm2 Hb2]
    with Hv
  · dsimp only; iframe
  imodintro
  iintro %hne
  have hfe : e ≠ 0 → ¬ FsNoErr := fun he hno => by
    obtain ⟨r0, hr⟩ := hne hno
    exact he (go.intoVal_inj (val.PairV.inj hr).2)
  ihave Hc := (show mcells (L := L) m.maps off (off + data.length)
      (pwCell m.size off data k (cfRange m bs off data.length)) ⊢ mcells (L := L) m.maps (cfLo m off)
      (off + data.length) (pwCell m.size off data k (cfRange m bs off data.length)) by rw [hlo]) $$ Hc
  iapply HΦ $$ %k %e %zs %(⟨hk, hke.2.1, hgap, hke.2.2.1, hzt, hfe⟩) [Hv Hm1 Hb1] Hc
  iapply (csOwnG_idle _ _ _ rfl).2
  iframe
  ipureintro
  refine ⟨finBytes_length hl hgap hk, hab, ?_, trivial⟩
  show fb ≤ pwSize m.size off k
  have := pwSize_ge3 m.size off k; omega



end ops

namespace EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [os.Assumptions]

/-- `os.File.WriteAt.tripleCrashG` (`Proof/os/CrashStSpec.lean`) below `maxBytes`, every error arm
witnessing that the file system can fail (`¬ FsNoErr`). -/
abbrev os.File.WriteAt.tripleCrashGN : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (data : List w8)
    (dqs : DFrac) (off : w64) (dq : DFrac) (d : OsFd) (N : Namespace) (I : IProp GF) [Persistent I] (Tok : CSt → IProp GF) (Ok : CSt → Prop)
    (_hacc : CsAcc (GF := GF) N I Tok Ok d.ino) (m : OsMeta)
    (bs : List ByteG) (fa fb : Nat),
  d.writable = true → 0 ≤ off.toInt → off.toNat ≤ m.size → off.toNat + data.length ≤ maxBytes →
  off.toNat + data.length < 2 ^ 63 →
  0 < data.length → data.length ≤ 0x40000000 →
  ↑osN ⊆ (⊤ : CoPset) \ ↑N → (off.toNat + data.length ≤ fa ∨ fb ≤ off.toNat) →
  (∀ nn m' bs', WReach m bs off.toNat data nn m' bs' →
    Ok ⟨m', bs', fa, fb, .idle⟩ ∧ (nn < data.length → ∀ t n,
      PwFresh m' bs' (off.toNat + nn) (data.drop nn) n →
      Ok ⟨m', bs', fa, fb, .write t (off.toNat + nn) (data.drop nn) n⟩)) →
  {{ osInv (GF := GF) ∗ I ∗ os.ownFile (GF := GF) f fd name dqf ∗
      sl ↦*{dqs} data ∗ osFd (GF := GF) fd dq d ∗
      csOwnG (GF := GF) Tok d.ino ⟨m, bs, fa, fb, .idle⟩ ∗
      mcellsAny (GF := GF) m.maps off.toNat (off.toNat + data.length) }}
    (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"WriteAt")) (Val #sl))
      (Val #off))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile f fd name dqf ∗ sl ↦*{dqs} data ∗ osFd fd dq d ∗
      mcellsAny m.maps off.toNat (off.toNat + data.length) ∗
      ∃ (nn : Nat) (m' : OsMeta) (bs' : List ByteG),
        ⌜WReach m bs off.toNat data nn m' bs' ∧
          ((n = W64 data.length ∧ err = interface.nil ∧ nn = data.length ∧
              off.toNat + data.length ≤ m'.size ∧
              ∀ i < data.length, (bs'[off.toNat + i]?).map Prod.fst = data[i]?) ∨
           (n = W64 0 ∧ err ≠ interface.nil ∧ ¬ FsNoErr))⌝ ∗
        csOwnG (GF := GF) Tok d.ino ⟨m', bs', fa, fb, .idle⟩ }}

theorem os.File.WriteAt.wp_proofCrashGN : os.File.WriteAt.tripleCrashGN (GF := GF) (hG := hG) := by
  intro f fd name dqf sl data dqs off dq d N I _ Tok Ok hacc m bs fa fb hwr hoff hgap hmb hbig hn hn2 hN hfz hW
  unfold os.ownFile
  wp_start as ⟨#Hos, #Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, Hsl, Hosfd, Hown, Hc⟩
  icases csOwnG_wf _ _ _ $$ Hown with %Hwf
  have hlen : bs.length = m.size := Hwf.1
  ihave #Hf2 := Hf
  iStructNamed Hf2
  icases ownSlice_len sl dqs data $$ Hsl with %Hlen
  icases ownSlice_wf sl dqs data $$ Hsl with %Hwfs
  try wp_auto
  have h0 : ¬ (sint.Z off < sint.Z (W64 0)) := by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hoff
  rw [decide_eq_false h0]
  try wp_auto
  have hl0 : sl.len ≠ W64 0 := by
    intro h; have h1 := Hlen.1; rw [h, show sint.nat (W64 0) = 0 from rfl] at h1; omega
  rw [decide_eq_false hl0]
  try wp_auto
  try simp only [os.modelMaxRW]
  have hslz : sint.Z sl.len = data.length := by
    have h1 := Hlen.1; have h2 := Hlen.2
    simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  -- the invariant: a state the loop reached, `nn` of the bytes written
  obtain ⟨nnv, hnnv⟩ : ∃ nnv : w64, nnv = W64 0 := ⟨_, rfl⟩
  ihave Hnnp : (nn_ptr ↦ nnv : IProp GF) $$ [nn]
  · rw [hnnv]; iexact nn
  obtain ⟨m', hm'⟩ : ∃ m', m' = m := ⟨_, rfl⟩
  obtain ⟨bs', hbs'⟩ : ∃ bs', bs' = bs := ⟨_, rfl⟩
  have hR : WReach m bs off.toNat data nnv.toNat m' bs' := by
    subst hm' hbs' hnnv; exact .refl
  have hnn : nnv.toNat < data.length := by subst hnnv; exact hn
  have hS : off.toNat + nnv.toNat ≤ m'.size := by subst hnnv hm'; exact hgap
  have hpre : ∀ i < nnv.toNat, (bs'[off.toNat + i]?).map Prod.fst = data[i]? := by
    subst hnnv; intro i hi; exact absurd hi (Nat.not_lt_zero _)
  ihave Hown := (show csOwnG (GF := GF) Tok d.ino ⟨m, bs, fa, fb, .idle⟩ ⊢
    csOwnG (GF := GF) Tok d.ino ⟨m', bs', fa, fb, .idle⟩ by rw [hm', hbs']) $$ Hown
  clear hm' hbs' hnnv
  wp_for_bind
  iloeb as IH generalizing %m' %bs' %nnv %hR %hnn %hS %hpre Hown Hosfd Hsl Hfd Hc HΦ
  wp_for_step
  have hNar := (hR.wIn hlen hgap).1
  -- one attempt, from `nn`
  have hnnz : sint.Z nnv = nnv.toNat := by
    simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  have hnnn : sint.nat nnv = nnv.toNat := by simp [sint.nat, hnnz]
  try wp_auto
  have hmax : ¬ (sint.Z (W64 1073741824) < sint.Z (sl.len - nnv)) := by
    have hsub : sint.Z (sl.len - nnv) = sint.Z sl.len - sint.Z nnv := by
      have : sint.Z nnv ≤ sint.Z sl.len := by rw [hnnz, hslz]; omega
      have : 0 ≤ sint.Z nnv := by rw [hnnz]; omega
      word
    rw [hsub, hslz, hnnz, show sint.Z (W64 1073741824) = 1073741824 from rfl]; omega
  rw [decide_eq_false hmax]
  try wp_auto
  have hsb : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap := by
    rw [hnnz, hslz]; omega
  rw [if_pos hsb]
  ihave ⟨Hsl1, Hsl2⟩ := (ownSlice_split_all nnv sl dqs data ⟨by omega, by omega⟩).1 $$ Hsl
  rw [hnnn]
  wp_apply wp_bytes_to_string _ (data.drop nnv.toNat) dqs $$ Hsl2 as Hsl2
  ihave Hsl := (ownSlice_split_all nnv sl dqs data ⟨by omega, by omega⟩).2 $$ [Hsl1 Hsl2]
  · rw [hnnn]; iframe
  have hoffv : (off + nnv).toNat = off.toNat + nnv.toNat := by
    rw [BitVec.toNat_add]; apply Nat.mod_eq_of_lt; omega
  have hoffv' : 0 ≤ (off + nnv).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hoffv]; omega)]; omega
  have hdl : (data.drop nnv.toNat).length = data.length - nnv.toNat := List.length_drop
  have hgap' : (off + nnv).toNat ≤ m'.size := by rw [hoffv]; exact hS
  have hfz' : (off + nnv).toNat + (data.drop nnv.toNat).length ≤ fa ∨ fb ≤ (off + nnv).toNat := by
    rw [hoffv, hdl]; omega
  have hcl : cfLo m' (off + nnv).toNat = off.toNat + nnv.toNat := by
    rw [hoffv]; unfold cfLo; omega
  have hend : (off + nnv).toNat + (data.drop nnv.toNat).length = off.toNat + data.length := by
    rw [hoffv, hdl]; omega
  -- the cells this attempt takes
  ihave ⟨Hc1, Hc2⟩ := mcellsAny_split m.maps off.toNat (off.toNat + nnv.toNat)
    (off.toNat + data.length) (by omega) (by omega) $$ Hc
  ihave Hc2 := (show mcellsAny (GF := GF) m.maps (off.toNat + nnv.toNat) (off.toNat + data.length) ⊢
    mcellsAny m'.maps (cfLo m' (off + nnv).toNat) ((off + nnv).toNat + (data.drop nnv.toNat).length)
      by rw [hcl, hend, hNar.maps]) $$ Hc2
  have hdne : data.drop nnv.toNat ≠ [] := by
    intro h; have := congrArg List.length h; rw [hdl] at this; simp at this; omega
  have hW1 : ∀ t n, PwFresh m' bs' (off + nnv).toNat (data.drop nnv.toNat) n →
      Ok ⟨m', bs', fa, fb, .write t (off + nnv).toNat (data.drop nnv.toNat) n⟩ := by
    intro t n hfr; rw [hoffv] at hfr ⊢; exact (hW _ _ _ hR).2 hnn t n hfr
  try wp_auto
  wp_stub os.fsPWrite.impl
  wp_apply wp_osPWriteStart_g fd (off + nnv) (data.drop nnv.toNat) dq d N I Tok Ok hacc m' bs' fa fb
    hN hwr hoffv' hgap' hdne hfz' hW1 $$ Hos Hinv Hosfd Hown Hc2 as %t %nst %hfr Hosfd Hown
  have hW2 : ∀ k (zs : List Cands), k ≤ (data.drop nnv.toNat).length → (off + nnv).toNat ≤ m'.size →
      zs.length = pwSize m'.size (off + nnv).toNat k - m'.size → ZsOk m' zs →
      Ok ⟨pwPostK true m' (off + nnv).toNat (data.drop nnv.toNat) k nst,
        finBytes m' bs' (off + nnv).toNat (data.drop nnv.toNat) k nst zs, fa, fb, .idle⟩ := by
    intro k zs hk _ hzl hz; rw [hoffv] at hzl ⊢
    exact (hW _ _ _ (hR.step k _ nst zs hnn (by rw [hdl] at hk; exact hk) (.inl rfl) hzl hz (by rw [hoffv] at hfr; exact hfr))).1
  wp_apply wp_osPWriteFinish_gN t d.ino (off + nnv).toNat (data.drop nnv.toNat) nst N I Tok Ok hacc m'
    bs' fa fb hN (by rw [hoffv]; omega) hW2 $$ Hos Hinv Hown as %k %e %zs %hke Hown Hc2
  obtain ⟨hk, hke, -, hzl, hzt, hfe⟩ := hke
  rw [hdl] at hk
  have hv := fin_vals (n := nst) (zs := zs) hNar.len hS (Nat.le_refl _) (by omega) hk hpre
  rw [← hoffv, Nat.max_eq_right (Nat.le_add_right _ _)] at hv
  obtain ⟨hS', hpre'⟩ := hv
  have hRs : ∀ nn', (nn' = nnv.toNat + k ∨ nn' = nnv.toNat) →
      WReach m bs off.toNat data nn' (pwPostK true m' (off + nnv).toNat (data.drop nnv.toNat) k nst)
        (finBytes m' bs' (off + nnv).toNat (data.drop nnv.toNat) k nst zs) := by
    intro nn' h; rw [hoffv] at hzl hfr ⊢; exact hR.step k nn' nst zs hnn hk h hzl hzt hfr
  -- the cells back
  ihave Hc2 := mcells_any _ _ _ _ $$ Hc2
  ihave Hc2 := (show mcellsAny (GF := GF) m'.maps (cfLo m' (off + nnv).toNat)
      ((off + nnv).toNat + (data.drop nnv.toNat).length) ⊢
    mcellsAny m.maps (off.toNat + nnv.toNat) (off.toNat + data.length)
      by rw [hcl, hend, hNar.maps]) $$ Hc2
  ihave Hc := mcellsAny_merge m.maps off.toNat (off.toNat + nnv.toNat) (off.toNat + data.length)
    (by omega) (by omega) $$ [Hc1 Hc2]
  · iframe
  have hsln : sl.len = W64 data.length := by
    apply BitVec.eq_of_toInt_eq
    simp only [sint.Z] at hslz
    rw [hslz, W64, BitVec.toInt_ofInt, Int.bmod]; first | (split <;> omega) | (dsimp only; split <;> omega)
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ %_ %_ %nnv %(hRs _ (.inr rfl))
      %hnn %(by show _ ≤ pwSize _ _ _; have := pwSize_ge3 m'.size (off + nnv).toNat k; omega)
      %(fun i hi => hpre' i (by omega)) Hown Hosfd Hsl Hfd Hc HΦ [$] [$] [$] [$] [$] [$] [$] [$]
  · rw [decide_eq_false he4]
    try wp_auto
    have hWk : (W64 k).toNat = k := by
      simp only [W64]; rw [BitVec.toNat_ofInt]; omega
    have hnk : (nnv + W64 k).toNat = nnv.toNat + k := by
      rw [BitVec.toNat_add, hWk]; exact Nat.mod_eq_of_lt (by omega)
    by_cases hfull : nnv + W64 k = sl.len
    · rw [decide_eq_true hfull]
      try wp_auto
      have hfk : nnv.toNat + k = data.length := by
        have := congrArg BitVec.toNat hfull; rw [hnk, hsln] at this
        simp only [W64] at this; rw [BitVec.toNat_ofInt] at this; omega
      by_cases he0 : e = W64 0
      · rw [decide_eq_true he0]
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe
        isplitl []
        · (repeat' isplitl []) <;> iassumption
        · ipureintro
          exact ⟨_, hRs _ (.inl rfl), .inl ⟨hsln, rfl, hfk, by show _ ≤ pwSize _ _ _; omega,
            fun i hi => hpre' i (by omega)⟩⟩
      · rw [decide_eq_false he0]
        try wp_auto
        simp only [decide_eq_false he0, Bool.not_false]
        try wp_auto
        wp_apply os.modelWrapErrno.wp_proof _ inner name e $$ Hn as %pe
        wp_for_post
        iapply HΦ
        iframe
        isplitl []
        · (repeat' isplitl []) <;> iassumption
        · ipureintro
          exact ⟨_, hRs _ (.inl rfl), .inr ⟨rfl, (by intro h; cases h), hfe (fun h => he0 (by rw [h]; rfl))⟩⟩
    · rw [decide_eq_false hfull]
      try wp_auto
      by_cases he0 : e = W64 0
      · -- a short write: the next attempt from `nn + k`
        rw [decide_eq_true he0]
        simp only [Bool.not_true]
        try wp_auto
        have hne : nnv.toNat + k ≠ data.length := by
          intro hc; apply hfull; apply BitVec.eq_of_toNat_eq
          rw [hnk, hsln]; simp only [W64]; rw [BitVec.toNat_ofInt]; omega
        wp_for_post
        inext
        iapply IH $$ %_ %_ %(nnv + W64 k) %(by rw [hnk]; exact hRs _ (.inl rfl))
          %(by rw [hnk]; omega) %(by rw [hnk]; show _ ≤ pwSize _ _ _; omega)
          %(fun i hi => hpre' i (by rw [hnk] at hi; omega)) Hown Hosfd Hsl Hfd Hc HΦ [$] [$] [$] [$] [$] [$] [$] [$]
      · rw [decide_eq_false he0]
        simp only [Bool.not_false]
        try wp_auto
        wp_apply os.modelWrapErrno.wp_proof _ inner name e $$ Hn as %pe
        wp_for_post
        iapply HΦ
        iframe
        isplitl []
        · (repeat' isplitl []) <;> iassumption
        · ipureintro
          exact ⟨_, hRs _ (.inl rfl), .inr ⟨rfl, (by intro h; cases h), hfe (fun h => he0 (by rw [h]; rfl))⟩⟩


theorem os.File.WriteAt.wp_proof_crashILGR : os.File.WriteAt.specCrashILGR (GF := GF) (hG := hG) := by
  intro A _ f fd name dqf sl data dqs off dq d N i γ γa γc Ok R _ a m bs hi hwr hoff hgap hmb hbig hn hn2
    hN hW
  subst hi
  iintro %Φ ⟨#Hos, #Hinv, Hf, Hsl, Hfd, Hown, Hb, Hc⟩ HΦ
  ihave Hown := (csOwnI_split d.ino γ γa ⟨m, bs, 0, 0, .idle⟩ a rfl rfl rfl).2 $$ [Hown Hb]
  · iframe
  iunfold csOwnI at Hown
  iapply (os.File.WriteAt.wp_proofCrashGN f fd name dqf sl data dqs off dq d N
    (csInvIR (GF := GF) N d.ino γ γa γc Ok R) (csTokI γ γa a) (Ok a) (csI_accR R N d.ino γ γa γc Ok a)
    m bs 0 0 hwr hoff hgap hmb hbig hn hn2 hN (.inr (Nat.zero_le _)) hW) $$ [Hf Hsl Hfd Hown Hc]
  · iframe; iframe #
  inext
  iintro %n %err ⟨Hf, Hsl, Hfd, Hc, %nn, %m', %bs', %Hr, Hown⟩
  ihave Hown : csOwnI (GF := GF) d.ino γ γa ⟨m', bs', 0, 0, .idle⟩ a $$ [Hown]
  · unfold csOwnI; iexact Hown
  icases (csOwnI_split d.ino γ γa ⟨m', bs', 0, 0, .idle⟩ a rfl rfl rfl).1 $$ Hown with ⟨Hown, Hb⟩
  iapply HΦ $$ %n %err
  iframe Hf Hsl Hfd Hc
  iexists nn, m', bs'
  iframe Hown Hb
  ipureintro; exact Hr

end proof

end EtcdGrove
end Perennial
