/- Lean-first (no Rocq counterpart).

# The tail's writer under coverage: a write past `maxBytes` leaves the tail full (unit `wal-stuck`)

Unit `wal-stuck`, step 2 (`notes/wal-units/stuck.md`; #50, 7402275073, 7420253720). Under `NoIoErr` with
every inode covered, the only error a write on the tail can meet is `EFBIG` at ext4's `s_maxbytes`
(`fsExt`'s `maxBytes`): every attempt below it has a success (`fsExt` cuts a crossing write short at the
page-aligned `maxBytes`), so `NoIoErr` gives it errno 0, and an attempt at `maxBytes` has none. The trusted
model's `Write` keeps the offset past what landed on an error (`models/os/model.go`, `os.File.Write`;
`os-write-error`, #50 7402464743). So a write that fails leaves the tail **full**: offset, write position
and size at `maxBytes`, the tail's resources all kept.

* `wp_tailWriteWS`: `wp_tailWriteWNE` without its bound on the write's end; the error arm keeps the offset,
  the tail's key, its variable's half and the file's halves.
* `walTailSk`, `tailWBS`, `wal.tailWriterWS`: the stuck tail, and the tail's writer whose failed write
  leaves it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailWriterWNE

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section tail
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]
variable {Sio : IoSet} [FsStepSat (NoIoErr Sio)]

/-- **`(*os.File).Write` on the tail, under coverage** (`NoIoErr`, every inode covered; unit `wal-stuck`):
the loop of `wp_tailWriteWNE`, its attempts below `maxBytes` over `wp_tailPWriteFinishWNE` (errno 0), those
at `maxBytes` over `wp_tailPWriteFinishW` (nothing lands; `EINTR` retried). The write position and the tail's
size at most `maxBytes` before. On success as `wp_tailWriteWNE`; on an error the write stopped at `maxBytes`
(`wr + n = maxBytes`, `n` the bytes landed), the offset there, the tail's key, its variable's half at
`maxBytes` and the file's halves kept. -/
theorem wp_tailWriteWS (hS0 : ∀ st i, Sio.ino st i) (Mr : WalMarshal) (R : Roots) (jr : Ino)
    (r : GoString) (dir : GoString) (γ : GName) (H : List (WalOpG WalEnt)) (md : List w8)
    (cuts : List Nat) (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice)
    (data : List w8) (dqs : DFrac) (o : w64) (wr : Nat) (dq : DFrac) (d : OsFd) (m : OsMeta)
    (bs : List ByteG) (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true) (h0 : 0 ≤ o.toInt)
    (hwrn : o.toNat = wr) (hn : 0 < data.length) (hin : wr ≤ m.size)
    (hmax : o.toInt + data.length < 2 ^ 62)
    (hS : data <+: (tailStream Mr H md cuts).drop wr) (hm : TailMetaW m bs) (hlw : LoWr m wr)
    (hwrM : wr ≤ maxBytes) (hszM : m.size ≤ maxBytes) :
    {{ walAreaOk walCodec Mr R jr r ∗ os.ownFile f fd name dqf ∗ os.ownOff f o ∗
        sl ↦*{dqs} data ∗ osFd fd dq d ∗ walTailKey (W := W) dir γ ∗
        tailVar (W := W) γ ((H, md, cuts, wr, d.ino, none) : TailG) ∗
        osMeta d.ino (DFrac.own (1 : Qp).half) m ∗ osBytes d.ino 0 (DFrac.own (1 : Qp).half) bs }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile f fd name dqf ∗ sl ↦*{dqs} data ∗
        ((⌜err = interface.nil ∧ n = W64 data.length⌝ ∗ os.ownOff f (o + W64 data.length) ∗
            osFd fd dq d ∗ walTailKey (W := W) dir γ ∗
            tailVar (W := W) γ ((H, md, cuts, wr + data.length, d.ino, none) : TailG) ∗
            ∃ (m' : OsMeta) (bs' : List ByteG), osMeta d.ino (DFrac.own (1 : Qp).half) m' ∗
              osBytes d.ino 0 (DFrac.own (1 : Qp).half) bs' ∗ ⌜TailMetaW m' bs' ∧
                m'.size = max m.size (wr + data.length) ∧
                wr + data.length ≤ maxBytes ∧ LoWr m' (wr + data.length)⌝) ∨
         (⌜err ≠ interface.nil ∧ wr + n.toNat = maxBytes ∧ n.toNat < data.length⌝ ∗ errOkOrNil err ∗
            os.ownOff f (o + n) ∗ osFd fd dq d ∗ walTailKey (W := W) dir γ ∗
            tailVar (W := W) γ ((H, md, cuts, maxBytes, d.ino, none) : TailG) ∗
            ∃ (m' : OsMeta) (bs' : List ByteG), osMeta d.ino (DFrac.own (1 : Qp).half) m' ∗
              osBytes d.ino 0 (DFrac.own (1 : Qp).half) bs' ∗ ⌜TailMetaL m' bs' (wr + data.length) ∧
                m'.size = maxBytes ∧ LoWr m' maxBytes⌝)) }} := by
  subst hwrn
  unfold os.ownOff
  wp_start as ⟨#Harea, Hf, ⟨%inner, #Hfi, Ho⟩, Hsl, Hosfd, Hk, Hv, Hm, Hb⟩
  ihave #Hf2 := Hfi
  iStructNamed Hf2
  icases ownSlice_len sl dqs data $$ Hsl with %Hlen
  icases ownSlice_wf sl dqs data $$ Hsl with %Hwfs
  iunfold os.ownFile at Hf
  icases Hf with ⟨%inner0, #Hf0, Hfd, #Hn, #Hn0b, #Hap0, #Hsys⟩
  icombine Hfi Hf0 gives %hin0
  cases hin0
  try wp_auto
  have hsl0 : sl.len = W64 data.length := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2; word
  rw [decide_eq_false (show ¬ sint.Z fd < sint.Z (W64 0) by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd)]
  try wp_auto
  rw [decide_eq_false (show ¬ sl.len = W64 0 by
    rw [hsl0]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofInt] at this; omega)]
  try wp_auto
  rw [decide_eq_false (show ¬ sint.Z o < sint.Z (W64 0) by
    rw [show sint.Z (W64 0) = 0 from rfl]; simp only [sint.Z]; omega)]
  try wp_auto
  have hsum : sint.Z (o + sl.len) = o.toInt + data.length := by
    rw [hsl0]; simp only [sint.Z]; word
  rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (o + sl.len) by
    rw [hsum, show sint.Z (W64 0x4000000000000000) = 2 ^ 62 from rfl]; omega)]
  try wp_auto
  have hbig : o.toNat + data.length < 2 ^ 63 := by
    have := BitVec.toInt_eq_toNat_cond o; split at this <;> omega
  clear hsum hsl0
  try simp only [os.modelMaxRW]
  have hslz : sint.Z sl.len = (data.length : Int) := by
    have h1 := Hlen.1; have h2 := Hlen.2
    simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  have hL63 : data.length < 2 ^ 63 := by omega
  have hsln : sl.len = W64 (data.length : Int) := tw_len sl.len data.length hslz hL63
  have hcap : (data.length : Int) ≤ sint.Z sl.cap := by rw [← hslz]; exact Hwfs.2
  clear Hlen Hwfs
  obtain ⟨nnv, hnnv⟩ : ∃ nnv : w64, nnv = W64 0 := ⟨_, rfl⟩
  ihave Hnnp : (nn_ptr ↦ nnv : IProp GF) $$ [nn]
  · rw [hnnv]; iexact nn
  -- the loop's state: `nn` bytes written, the record's write position `wr` (at most one chunk
  -- past them: an attempt that `EINTR` stopped may have written past `nn`), the tail `m'`, `bs'`
  obtain ⟨m', hm'⟩ : ∃ m', m' = m := ⟨_, rfl⟩
  obtain ⟨bs', hbs'⟩ : ∃ bs', bs' = bs := ⟨_, rfl⟩
  obtain ⟨wr, hwr0⟩ : ∃ wr : Nat, wr = o.toNat := ⟨_, rfl⟩
  have hW0 : (W64 0).toNat = 0 := rfl
  have hnn : nnv.toNat < data.length := by subst hnnv; rw [hW0]; exact hn
  have hwa : o.toNat + nnv.toNat ≤ wr := by subst hnnv hwr0; rw [hW0]; omega
  have hwb : wr ≤ o.toNat + data.length := by subst hwr0; omega
  have hwc : wr ≤ o.toNat + nnv.toNat + 1073741824 := by subst hnnv hwr0; rw [hW0]; omega
  have hre : o.toNat + nnv.toNat = wr ∨
      ∃ q ∈ (bs'.getD (o.toNat + nnv.toNat) (0, [])).2, 0 < q.2 := by
    subst hnnv hwr0; left; rw [hW0]; rfl
  have hm2 : TailMetaL m' bs' (o.toNat + data.length) ∧ m'.size = max m.size wr ∧
      wr ≤ max o.toNat maxBytes ∧ LoWr m' (o.toNat + data.length) := by
    subst hm' hbs' hwr0
    exact ⟨hm.tailMetaL _, twW_init _ _ hin, Nat.le_max_left _ _, hlw.mono (Nat.le_add_right _ _)⟩
  have hlo : m'.lo ≤ m.size := by subst hm'; exact hm.2.2.2.1
  ihave Hm := (show osMeta d.ino (DFrac.own (1 : Qp).half) m ⊢
    osMeta d.ino (DFrac.own (1 : Qp).half) m' by rw [hm']) $$ Hm
  ihave Hb := (show osBytes d.ino 0 (DFrac.own (1 : Qp).half) bs ⊢
    osBytes d.ino 0 (DFrac.own (1 : Qp).half) bs' by rw [hbs']) $$ Hb
  ihave Hv := (show tailVar (W := W) γ ((H, md, cuts, o.toNat, d.ino, none) : TailG) ⊢
    tailVar (W := W) γ ((H, md, cuts, wr, d.ino, none) : TailG) by rw [hwr0]) $$ Hv
  clear hm' hbs' hnnv hwr0 hW0
  wp_for_bind
  iloeb as IH generalizing %m' %bs' %nnv %wr %hnn %hwa %hwb %hwc %hre %hm2 %hlo Hm Hb Hv Hk
    Hosfd Hsl Hfd Ho HΦ
  wp_for_step
  -- one attempt, from `nn`
  have hnn63 : nnv.toNat < 2 ^ 63 := Nat.lt_trans hnn hL63
  have hnnz := tw_toInt nnv hnn63
  have hnnn := tw_nat nnv hnn63
  have hsub := tw_sub sl.len nnv data.length hslz (Nat.le_of_lt hnn) hL63
  try wp_auto
  by_cases hA : 1073741824 < data.length - nnv.toNat
  rw [decide_eq_true (show sint.Z (W64 1073741824) < sint.Z (sl.len - nnv) by
    rw [hsub, show sint.Z (W64 1073741824) = 1073741824 from rfl]; exact (tw_dec _ _).2 hA)]
  try wp_auto
  have hmx := tw_addMax nnv (by omega)
  obtain ⟨hs1, hs2, hs3, hs4⟩ := tw_sbBig nnv.toNat data.length _ hcap hA
  have hsb : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z (nnv + W64 1073741824) ∧
      sint.Z (nnv + W64 1073741824) ≤ sint.Z sl.cap := by
    rw [hnnz, hmx]; exact ⟨hs1, hs2, hs3⟩
  rw [if_pos hsb]
  have hsb' : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z (nnv + W64 1073741824) ∧
      sint.Z (nnv + W64 1073741824) ≤ sint.Z sl.len := by
    rw [hnnz, hmx, hslz]; exact ⟨hs1, hs2, hs4⟩
  ihave ⟨Hs0, Hs1, Hs2⟩ := (ownSlice_slice nnv (nnv + W64 1073741824) sl dqs data hsb').1 $$ Hsl
  wp_apply wp_bytes_to_string _ _ dqs $$ Hs1 as Hs1
  ihave Hsl := (ownSlice_slice nnv (nnv + W64 1073741824) sl dqs data hsb').2 $$ [Hs0 Hs1 Hs2]
  · iframe
  have hc : 0 < (subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length ∧
      (subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length ≤
        data.length - nnv.toNat ∧
      ((subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length =
        data.length - nnv.toNat ∨
       (subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length = 1073741824) ∧
      (subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data).length ≤ 1073741824 := by
    have e : sint.nat (nnv + W64 1073741824) = nnv.toNat + 1073741824 := by
      show (sint.Z _).toNat = _; exact tw_toNat_int _ _ hmx
    simp only [subslice, List.length_drop, List.length_take, hnnn, e]
    rw [tw_lenBig _ _ hA]
    exact ⟨by decide, Nat.le_of_lt hA, Or.inr rfl, Nat.le_refl _⟩
  have hcp : subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data <+:
      data.drop nnv.toNat := by
    simp only [subslice, hnnn]; rw [List.drop_take]; exact List.take_prefix _ _
  clear hmx hs1 hs2 hs3 hs4 hsb hsb'
  generalize subslice (sint.nat nnv) (sint.nat (nnv + W64 1073741824)) data = chunk at hc hcp ⊢
  rotate_left
  rw [decide_eq_false (show ¬ sint.Z (W64 1073741824) < sint.Z (sl.len - nnv) by
    rw [hsub, show sint.Z (W64 1073741824) = 1073741824 from rfl]; exact mt (tw_dec _ _).1 hA)]
  try wp_auto
  obtain ⟨hs1, hs2, hs3⟩ := tw_sbSmall nnv.toNat data.length _ hcap hnn
  have hsb : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap := by
    rw [hnnz, hslz]; exact ⟨hs1, hs2, hs3⟩
  rw [if_pos hsb]
  have hsb' : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.len := by
    rw [hnnz, hslz]; exact ⟨hs1, hs2, Int.le_refl _⟩
  ihave ⟨Hs0, Hs1, Hs2⟩ := (ownSlice_slice nnv sl.len sl dqs data hsb').1 $$ Hsl
  wp_apply wp_bytes_to_string _ _ dqs $$ Hs1 as Hs1
  ihave Hsl := (ownSlice_slice nnv sl.len sl dqs data hsb').2 $$ [Hs0 Hs1 Hs2]
  · iframe
  have hc : 0 < (subslice (sint.nat nnv) (sint.nat sl.len) data).length ∧
      (subslice (sint.nat nnv) (sint.nat sl.len) data).length ≤ data.length - nnv.toNat ∧
      ((subslice (sint.nat nnv) (sint.nat sl.len) data).length = data.length - nnv.toNat ∨
       (subslice (sint.nat nnv) (sint.nat sl.len) data).length = 1073741824) ∧
      (subslice (sint.nat nnv) (sint.nat sl.len) data).length ≤ 1073741824 := by
    have e : sint.nat sl.len = data.length := by
      show (sint.Z _).toNat = _; rw [hslz]; exact Int.toNat_natCast _
    simp only [subslice, List.length_drop, List.length_take, hnnn, e]
    rw [tw_lenSmall _ _ hA]
    exact ⟨Nat.sub_pos_of_lt hnn, Nat.le_refl _, Or.inl rfl, Nat.le_of_not_lt hA⟩
  have hcp : subslice (sint.nat nnv) (sint.nat sl.len) data <+: data.drop nnv.toNat := by
    simp only [subslice, hnnn]; rw [List.drop_take]; exact List.take_prefix _ _
  clear hs1 hs2 hs3 hsb hsb'
  generalize subslice (sint.nat nnv) (sint.nat sl.len) data = chunk at hc hcp ⊢
  all_goals
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hc
    have hcne : chunk ≠ [] := List.ne_nil_of_length_pos hc0
    obtain ⟨hoffv, hoffv'⟩ := tw_offAdd o nnv (by omega)
    have hin' : (o + nnv).toNat ≤ m'.size := by rw [hoffv]; exact twW_in _ _ _ _ hwa hm2.2.1
    have hE' : (o + nnv).toNat + chunk.length ≤ o.toNat + data.length := by
      rw [hoffv]; exact twW_E _ _ _ _ hc1 hnn
    have hS' : chunk <+: (tailStream Mr H md cuts).drop (o + nnv).toNat := by
      obtain ⟨t, ht⟩ := hS
      have e : (tailStream Mr H md cuts).drop (o + nnv).toNat = data.drop nnv.toNat ++ t := by
        have e1 : ((tailStream Mr H md cuts).drop o.toNat).drop nnv.toNat =
            (tailStream Mr H md cuts).drop (o + nnv).toNat := by
          rw [List.drop_drop, hoffv]; try (congr 1; omega)
        rw [← e1, ← ht, List.drop_append_of_le_length (by omega)]
      rw [e]; exact hcp.trans (List.prefix_append _ _)
    try wp_auto
    wp_stub os.fsPWrite.impl
    wp_apply wp_tailPWriteStartW Mr R jr r dir γ H md cuts wr m' bs' fd (o + nnv) chunk dq d
      (o.toNat + data.length) _ hwr
      hoffv' (by rw [hoffv]; exact hwa) (by rw [hoffv]; exact hre) hcne hin' hS' hm2.1
      $$ Harea Hosfd Hk Hv Hm Hb as %t %nst %hfr Hosfd Hfl
    by_cases hlt : o.toNat + nnv.toNat < maxBytes
    · -- below `maxBytes`: the attempt lands bytes, with no errno (`NoIoErr`)
      wp_apply wp_tailPWriteFinishWNE hS0 Mr R jr r dir γ H md cuts wr d.ino
        ⟨t, (o + nnv).toNat, chunk, nst, m', bs', none⟩ (o.toNat + data.length) _ rfl hfr.1 hm2.1 hin'
        (by show (o + nnv).toNat ≤ wr; rw [hoffv]; exact hwa) hE'
        (by show (o + nnv).toNat < maxBytes; rw [hoffv]; exact hlt) hS'
        $$ Harea Hfl as %k %zs %hke Hk Hv Hm Hb
      generalize he00 : (0 : w64) = e
      dsimp only at hke
      obtain ⟨hk, hke2, hkM, hmL, hmW, hsz, hcand⟩ := hke
      have hnst : 0 < nst := hfr.1
      clear hS' hfr
      rw [hoffv] at hkM hmL hmW hsz hcand hin' hE' ⊢
      obtain ⟨hst1, hst2, hst3⟩ := twW_step m.size wr (o.toNat + nnv.toNat) k m'.size maxBytes o.toNat
        hm2.2.1 hwa hm2.2.2.1 hkM
      have hm2' : TailMetaL (pwPostK true m' (o.toNat + nnv.toNat) chunk k nst)
          (finBytes m' bs' (o.toNat + nnv.toNat) chunk k nst zs) (o.toNat + data.length) ∧
          (pwPostK true m' (o.toNat + nnv.toNat) chunk k nst).size =
            max m.size (max wr (o.toNat + nnv.toNat + k)) ∧
          max wr (o.toNat + nnv.toNat + k) ≤ max o.toNat maxBytes ∧
          LoWr (pwPostK true m' (o.toNat + nnv.toNat) chunk k nst) (o.toNat + data.length) :=
        ⟨hmL, hsz.trans hst1, hst2, hm2.2.2.2.pwK hin' hE' hk⟩
      have hcI := twW_cand (o.toNat + nnv.toNat) wr m'.size m.size k hwa hm2.2.1
      clear hmL hsz hkM
      obtain ⟨hx1, hx2, hx3⟩ := tw_max wr (o.toNat + nnv.toNat + k)
      generalize max wr (o.toNat + nnv.toNat + k) = w' at hx1 hx2 hx3 hm2' hcI ⊢
      try wp_auto
      by_cases he4 : e = W64 4
      · exact absurd (he00.trans he4) (by decide)
      try rw [decide_eq_false he4]
      try wp_auto
      subst he00
      try rw [show decide ((0 : w64) = W64 0) = true from decide_eq_true rfl]
      try simp only [Bool.not_true]
      try wp_auto
      have hnk := tw_addk nnv k (by omega)
      by_cases hfull : nnv.toNat + k = data.length
      · rw [decide_eq_true (show nnv + W64 (k : Int) = sl.len by
          rw [hsln]; exact (tw_full_iff nnv k data.length (by omega) hL63).2 hfull)]
        try wp_auto
        have ew := tw_full _ _ _ _ _ _ hwb hfull hx1 hx2 hx3
        subst ew
        wp_for_post
        iapply HΦ
        iframe Hsl
        isplitl [Hfd]
        · unfold os.ownFile; iexists inner; iframe; (repeat' isplitl []) <;> iassumption
        ileft
        iframe Hosfd Hk Hv
        isplitr
        · ipureintro; exact ⟨rfl, hsln⟩
        isplitl [Ho]
        · iexists inner; rw [← hsln]; iframe; iassumption
        iexists _, _
        iframe Hm Hb
        have hfu := twW_full o.toNat nnv.toNat data.length k chunk.length hfull hk hc1
        ipureintro
        exact ⟨hmW hfu.1 hfu.2, hm2'.2.1, by have := hm2'.2.2.1; omega, hm2'.2.2.2⟩
      · rw [decide_eq_false (show ¬ nnv + W64 (k : Int) = sl.len by
          rw [hsln]; exact mt (tw_full_iff nnv k data.length (by omega) hL63).1 hfull)]
        try wp_auto
        -- a short write: the next attempt from `nn + k`
        wp_for_post
        inext
        obtain ⟨s1, s2, s3, s4, s5⟩ :=
          tw_short _ _ _ _ _ _ _ hnn hwa hwb hwc hc1 hc2 hk hfull hx1 hx2 hx3
        have hre' : o.toNat + (nnv + W64 (k : Int)).toNat = w' ∨
            ∃ q ∈ ((finBytes m' bs' (o.toNat + nnv.toNat) chunk k nst zs).getD
              (o.toNat + (nnv + W64 (k : Int)).toNat) (0, [])).2, 0 < q.2 := by
          rw [hnk]
          rcases s5 with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases twW_cand2 (o.toNat + nnv.toNat + k) wr _ w' hst3 hx2 hx3 with h3 | h3
            · left; rw [← Nat.add_assoc]; exact h3
            · right; rw [← Nat.add_assoc]; exact ⟨_, hcand _ h1 h2 h3, hnst⟩
        iapply IH $$ %(pwPostK true m' (o.toNat + nnv.toNat) chunk k nst)
          %(finBytes m' bs' (o.toNat + nnv.toNat) chunk k nst zs) %(nnv + W64 (k : Int)) %w'
          %(by rw [hnk]; exact s1) %(by rw [hnk]; exact s2) %s3 %(by rw [hnk]; exact s4)
          %hre' %hm2' %(by rw [pwPostK_lo]; omega) Hm Hb Hv Hk Hosfd Hsl Hfd Ho HΦ [$] [$] [$] [$] [$] [$]
          [$] [$]
    · -- at or past `maxBytes`: no success exists, so the attempt fails with nothing landed (`EINTR`: again)
      have hge : maxBytes ≤ (o + nnv).toNat := by rw [hoffv]; exact Nat.le_of_not_lt hlt
      wp_apply wp_tailPWriteFinishW Mr R jr r dir γ H md cuts wr d.ino
        ⟨t, (o + nnv).toNat, chunk, nst, m', bs', none⟩ (o.toNat + data.length) _ rfl hfr.1 hm2.1 hin'
        (by show (o + nnv).toNat ≤ wr; rw [hoffv]; exact hwa) hE' hS'
        $$ Harea Hfl as %k %e %zs %hke Hk Hv Hm Hb
      dsimp only at hke
      obtain ⟨hk, hke2, hkM, hmL, hmW, hsz, hcand⟩ := hke
      have hnst : 0 < nst := hfr.1
      clear hS' hfr
      rw [hoffv] at hkM hmL hmW hsz hcand hin' hE' hge ⊢
      have hk0 : k = 0 := by omega
      subst hk0
      have hwr' : wr = o.toNat + nnv.toNat := by have := hm2.2.2.1; omega
      obtain ⟨hst1, hst2, hst3⟩ := twW_step m.size wr (o.toNat + nnv.toNat) 0 m'.size maxBytes o.toNat
        hm2.2.1 hwa hm2.2.2.1 hkM
      have hm2' : TailMetaL (pwPostK true m' (o.toNat + nnv.toNat) chunk 0 nst)
          (finBytes m' bs' (o.toNat + nnv.toNat) chunk 0 nst zs) (o.toNat + data.length) ∧
          (pwPostK true m' (o.toNat + nnv.toNat) chunk 0 nst).size =
            max m.size (max wr (o.toNat + nnv.toNat + 0)) ∧
          max wr (o.toNat + nnv.toNat + 0) ≤ max o.toNat maxBytes ∧
          LoWr (pwPostK true m' (o.toNat + nnv.toNat) chunk 0 nst) (o.toNat + data.length) :=
        ⟨hmL, hsz.trans hst1, hst2, hm2.2.2.2.pwK hin' hE' hk⟩
      have hlo' : (pwPostK true m' (o.toNat + nnv.toNat) chunk 0 nst).lo ≤ m.size := by
        rw [pwPostK_lo]; omega
      have hcI := twW_cand (o.toNat + nnv.toNat) wr m'.size m.size 0 hwa hm2.2.1
      clear hmL hsz hkM
      obtain ⟨hx1, hx2, hx3⟩ := tw_max wr (o.toNat + nnv.toNat + 0)
      generalize max wr (o.toNat + nnv.toNat + 0) = w' at hx1 hx2 hx3 hm2' hcI ⊢
      try wp_auto
      by_cases he4 : e = W64 4
      · -- `EINTR`: the attempt again, from `nn`
        rw [decide_eq_true he4]
        try wp_auto
        wp_for_post
        inext
        obtain ⟨i1, i2, i3, i4⟩ := tw_eintr _ _ _ _ _ _ _ hwa hwb hwc hc1 hc3 hk hx1 hx2 hx3 hc0
        have hre' : o.toNat + nnv.toNat = w' ∨
            ∃ q ∈ ((finBytes m' bs' (o.toNat + nnv.toNat) chunk 0 nst zs).getD
              (o.toNat + nnv.toNat) (0, [])).2, 0 < q.2 :=
          Or.inl (by omega)
        iapply IH $$ %(pwPostK true m' (o.toNat + nnv.toNat) chunk 0 nst)
          %(finBytes m' bs' (o.toNat + nnv.toNat) chunk 0 nst zs) %nnv %w'
          %hnn %i1 %i2 %i3 %hre' %hm2' %hlo' Hm Hb Hv Hk Hosfd Hsl Hfd Ho HΦ [$] [$] [$] [$] [$] [$]
          [$] [$]
      rw [decide_eq_false he4]
      try wp_auto
      by_cases he0 : e = W64 0
      · exfalso
        rcases hke2 with ⟨h1, -⟩ | h1
        · omega
        · exact h1 he0
      -- the attempt failed at `maxBytes`: the error, the tail full, its state kept
      simp only [decide_eq_false he0, Bool.not_false]
      try wp_auto
      wp_apply os.wp_wrapErrno_ok _ inner name e he0 $$ Hn Hsys as %pe #Hpe
      try wp_auto
      wp_for_post
      have hw'M : w' = maxBytes := by omega
      subst hw'M
      iapply HΦ
      iframe Hsl
      isplitl [Hfd]
      · unfold os.ownFile; iexists inner; iframe; (repeat' isplitl []) <;> iassumption
      iright
      iframe Hosfd Hk Hv
      isplitr
      · ipureintro
        refine ⟨fun h => (by cases h), by omega, hnn⟩
      isplitr
      · iapply errOkOrNil_of_fmtErrorOk; iexact Hpe
      isplitl [Ho]
      · iexists inner; iframe; iassumption
      iexists _, _
      iframe Hm Hb
      ipureintro
      refine ⟨hm2'.1, by rw [hm2'.2.1]; omega, Or.inr (by rw [pwPostK_lo]; omega)⟩

/-- **The tail's metadata after a write stopped at `maxBytes`** (unit `wal-stuck`): the program's tail facts
between the attempts of a write (`TailMetaL`, at the end `E` of the write that failed); the resize window
the write opened stays open, since no `sync` can close it any more. -/
def TailMetaSk (m : OsMeta) (bs : List ByteG) : Prop := ∃ E, TailMetaL m bs E

/-- **The tail full** (unit `wal-stuck`, `notes/wal-units/stuck.md`): the tail written up to ext4's
`s_maxbytes` (`fsExt`'s `maxBytes`), its offset and the record's write position there, its size
`maxBytes`. `fsExt` lands nothing at or past `maxBytes`, so every later write fails with nothing landed. -/
def walTailSk (f : Loc) (fd : w64) (name : GoString) (dir : GoString) (γ : GName) (i : Ino)
    (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (o0 : Nat) (out : List w8) :
    IProp GF :=
  iprop(walTailW (W := W) f fd name dir γ i H md cuts o0 maxBytes out TailMetaSk ∗
    ⌜o0 + out.length = maxBytes⌝)

/-- **What a write failing under coverage leaves of the tail** (`wal.tailWriterWS`): the tail full, with
a strict prefix `ys` of the failed write's bytes landed. -/
def tailWBS (f : Loc) (fd : w64) (name : GoString) (dir : GoString) (γ : GName) (i : Ino)
    (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (o0 : Nat) (out xs : List w8) :
    IProp GF :=
  iprop(∃ ys : List w8, ⌜ys <+: xs ∧ ys.length < xs.length⌝ ∗
    walTailSk (W := W) f fd name dir γ i H md cuts o0 (out ++ ys))

/-- **The tail's writer under coverage** (`NoIoErr`, every inode covered; unit `wal-stuck`): as
`wal.tailWriterWNE`, with no bound on the stream's end: a write that would end past `maxBytes` fails with
`EFBIG`, leaving the tail full (`tailWBS`), not lost. The tail's size at most `maxBytes` (`walHandleIn`'s
`sz ≤ 0xffffffff000`). -/
theorem wal.tailWriterWS (hS0 : ∀ st i, Sio.ino st i) (Mr : WalMarshal)
    (R : Roots) (jr : Ino) (r : GoString) (f : Loc) (fd : w64) (name dir : GoString) (γ : GName) (i : Ino)
    (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (o0 sz : Nat) (hszM : sz ≤ maxBytes) :
    ⊢ walAreaOk walCodec Mr R jr r -∗
      io.writerStreamPNE (wal.fileWi f) (tailOkW Mr H md cuts o0)
        (walTailWS (W := W) f fd name dir γ i H md cuts o0 sz)
        (tailWBS (W := W) f fd name dir γ i H md cuts o0) := by
  iintro #Harea
  unfold io.writerStreamPNE
  iintro !> %out %p %xs %dqp %hok %hx
  iintro !> %Φ ⟨HW, Hp⟩ HΦ
  iunfold walTailWS at HW
  icases HW with ⟨HW, %hob⟩
  iunfold walTailW at HW
  icases HW with ⟨Hf, ⟨%rd, %lo, %lk, Hfd, Hlkt⟩, Ho, Hk, %m, %bs, Hm, Hb, %hmb, Hv⟩
  obtain ⟨hsz, hm, hsz62, hfd0, hlw⟩ := hmb
  obtain ⟨hpre, hle⟩ := hok
  simp only [List.length_append] at hle
  have hn : 0 < xs.length := List.length_pos_iff.2 hx
  have hoN := os.W64_nat_toNat (o0 + out.length) (by omega)
  have hoI := os.W64_nat_toInt (o0 + out.length) (by omega)
  have hS : xs <+: (tailStream Mr H md cuts).drop (o0 + out.length) := by
    obtain ⟨t, ht⟩ := hpre
    have e1 : ((tailStream Mr H md cuts).drop o0).drop out.length =
        (tailStream Mr H md cuts).drop (o0 + out.length) := by
      rw [List.drop_drop]; try (congr 1; omega)
    rw [← e1, ← ht, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _
  have hin : o0 + out.length ≤ m.size := by rw [hsz]; exact Nat.le_max_right _ _
  have hmM : m.size ≤ maxBytes := by rw [hsz]; omega
  wp_apply (wp_tailWriteWS hS0 Mr R jr r dir γ H md cuts f fd name (DFrac.own 1) p xs dqp
      (W64 ((o0 + out.length : Nat) : Int)) (o0 + out.length) (DFrac.own 1) ⟨i, rd, true, lo, lk⟩ m bs hfd0
      rfl (by rw [hoI]; omega) hoN hn hin (by rw [hoI]; omega) hS hm hlw (by omega) hmM)
    $$ [Harea Hf Ho Hp Hfd Hk Hv Hm Hb] as %n %err ⟨Hf, Hp, Hres⟩
  · unfold tailVar; iframe; iexact Harea
  iapply HΦ
  iframe Hp
  icases Hres with (⟨%hres, Ho, Hfd, Hk, Hv, %m', %bs', Hm, Hb, %hmb⟩ |
    ⟨%herr, #Hek, Ho, Hfd, Hk, Hv, %m', %bs', Hm, Hb, %hmb⟩)
  · ileft
    obtain ⟨hmW, hsz', hmax, hlw'⟩ := hmb
    obtain ⟨p1, p2, p3⟩ := twW_post sz (o0 + out.length) xs.length m.size m'.size maxBytes hsz hsz'
      (by rw [hsz]; exact hsz62) (by rw [Nat.add_assoc]; exact hle)
      (Nat.le_trans hmax (Nat.le_max_right _ _)) hob
    isplitr
    · ipureintro
      refine ⟨hres.1, ?_⟩
      rw [hres.2]; simp only [sint.Z]; rw [os.W64_nat_toInt xs.length (by omega)]
    iunfold walTailWS
    rw [List.length_append, ← Nat.add_assoc]
    isplitl [Hf Hk Hfd Hlkt Ho Hm Hb Hv]
    · iunfold walTailW
      rw [List.length_append, ← Nat.add_assoc]
      iframe Hf Hk
      isplitl [Hfd Hlkt]
      · iexists rd, lo, lk; iframe
      isplitl [Ho]
      · rw [show W64 ((o0 + out.length : Nat) : Int) + W64 (xs.length : Int) =
            W64 ((o0 : Int) + ((out.length + xs.length : Nat) : Int)) by
          simp only [W64]; push_cast; rw [← BitVec.ofInt_add]; congr 1; omega]
        iexact Ho
      iexists m', bs'
      iframe Hm Hb
      isplitr
      · ipureintro; exact ⟨p1, hmW, p2, hfd0, hlw'⟩
      unfold tailVar
      try dsimp only
      iexact Hv
    · ipureintro; exact p3
  · iright
    obtain ⟨hne, hnM, hnl⟩ := herr
    obtain ⟨hmL, hszE, hlw'⟩ := hmb
    isplitr
    · ipureintro; exact hne
    iframe Hek
    unfold tailWBS
    iexists xs.take n.toNat
    isplitr
    · ipureintro
      refine ⟨List.take_prefix _ _, ?_⟩
      rw [List.length_take]; omega
    have hL : o0 + (out ++ xs.take n.toNat).length = maxBytes := by
      rw [List.length_append, List.length_take]; omega
    unfold walTailSk
    iunfold walTailW
    rw [hL]
    isplitl
    · iframe Hf Hk
      isplitl [Hfd Hlkt]
      · iexists rd, lo, lk; iframe
      isplitl [Ho]
      · have hLi : ((o0 : Int) + ((out ++ xs.take n.toNat).length : Int)) = ((maxBytes : Nat) : Int) := by
          have := hL; omega
        rw [hLi]
        rw [show W64 ((o0 + out.length : Nat) : Int) + n = W64 ((maxBytes : Nat) : Int) by
          apply BitVec.eq_of_toNat_eq
          have h64 : o0 + out.length + n.toNat < 2 ^ 64 := by
            have := hnM; unfold maxBytes at this; omega
          rw [BitVec.toNat_add, hoN, os.W64_nat_toNat _ (by unfold maxBytes; omega)]
          rw [Nat.mod_eq_of_lt h64]; exact hnM]
        iexact Ho
      iexists m', bs'
      iframe Hm Hb
      isplitr
      · ipureintro; exact ⟨hszE, ⟨_, hmL⟩, by unfold maxBytes; omega, hfd0, hlw'⟩
      unfold tailVar
      try dsimp only
      iexact Hv
    · ipureintro; rfl

end tail

end WalFs
end EtcdGrove
end Perennial

end
