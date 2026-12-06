/-
`db.init()` in crash mode (B7, `notes/bbolt-durability-core.md`; the fork's crash-safe `init`,
`issues/bbolt-init-not-crash-safe.md`): `DB__init.lean`'s proof over the crash invariant at phase
`init` (`Inv/BFileInit.lean`). The file (at most four pages, unmapped) is in its crash invariant, at the
value `initA` (`bfile_alloc_init`); `init`'s two writes (`wp_bWriteAtI`: the first over all of the file,
which it may grow; the second the two meta pages) and two syncs (`fdatasync.specI`, the phase still
`init`; `fdatasync.specID`, which moves the value to idle at `initC`) all succeed (crash mode records
`FsNoErr`), and the file holds `initImg`, in bbolt's idle shares (`bMeta p initC []`, `bBytes`). An
internal spec of `Open`'s crash mode (its `needsInit` branch).
-/
module

public import Proof.go_etcd_io.bbolt.Open.InitImage
public import Proof.go_etcd_io.bbolt.Open.InitPages
public import Proof.go_etcd_io.bbolt.Inv.FileHolds
public import Spec.go_etcd_io.bbolt.DB__initImage
public import Proof.go_etcd_io.bbolt.Inv.Locks
public import Proof.go_etcd_io.bbolt.Mmap.Infra
public import Proof.go_etcd_io.bbolt.Commit.MetaPage
public import Spec.go_etcd_io.bbolt.DB__pageInBuffer
public import Spec.go_etcd_io.bbolt.fdatasync
public import Spec.go_etcd_io.bbolt.internal.common.Page__SetId
public import Spec.go_etcd_io.bbolt.internal.common.Page__SetFlags
public import Spec.go_etcd_io.bbolt.internal.common.Page__SetCount
public import Spec.go_etcd_io.bbolt.internal.common.Page__Meta
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetMagic
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetVersion
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetPageSize
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetFreelist
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetRootBucket
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetPgid
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetTxid
public import Spec.go_etcd_io.bbolt.internal.common.Meta__SetChecksum
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Sum64
public import Spec.go_etcd_io.bbolt.internal.common.NewInBucket
public import Spec.os.File__WriteAt
public import Proof.go_etcd_io.bbolt.internal.common.Lemmas.Bytes
public import Spec.go_etcd_io.bbolt.fdatasyncI
public import Spec.os.CrashStILG
public import Spec.go_etcd_io.bbolt.DB__initC

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section lemmas
variable [GooseExts]

omit [GooseExts] in
theorem getD_append_w8 (A B : List w8) (b : Nat) :
    (A ++ B).getD b 0 = if b < A.length then A.getD b 0 else B.getD (b - A.length) 0 := by
  rw [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by assumption), ← List.getD_eq_getElem?_getD]
  · rw [List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]

/-- `init`'s first write's bytes are each zero or `initImg`'s. -/
theorem initPages_byte (b : Nat) : initPages.getD b 0 = 0 ∨ initPages.getD b 0 = initByte b := by
  unfold initPages initByte
  rw [initImg_split, getD_append_w8 (List.replicate 8192 (W8 0)) (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2)),
    getD_append_w8 (metaBuf (initMv 0) ++ metaBuf (initMv 1)) (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2)),
    List.length_replicate, metaBufs_length]
  split
  · left
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · right; rfl

/-- `init`'s first write's bytes: zero on the meta pages, `initImg`'s on pages 2 and 3. -/
theorem initPages_split (b : Nat) : initPages.getD b 0 = if b < 8192 then 0 else initByte b := by
  unfold initPages initByte
  rw [initImg_split, getD_append_w8 (List.replicate 8192 (W8 0)) (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2)),
    getD_append_w8 (metaBuf (initMv 0) ++ metaBuf (initMv 1)) (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2)),
    List.length_replicate, metaBufs_length]
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · rfl

/-- `init`'s second write's bytes are `initImg`'s. -/
theorem metaBufs_byte (b : Nat) :
    (metaBuf (initMv 0) ++ metaBuf (initMv 1)).getD b 0 = 0 ∨
      (metaBuf (initMv 0) ++ metaBuf (initMv 1)).getD b 0 = initByte b := by
  unfold initByte
  rw [initImg_split, getD_append_w8 (metaBuf (initMv 0) ++ metaBuf (initMv 1)) (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2)), metaBufs_length]
  split
  · right; rfl
  · left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [metaBufs_length]; omega)]
    rfl

/-- A list's byte through `getD`. -/
theorem getElem?_of_getD {l : List w8} {b : Nat} (h : b < l.length) : l[b]? = some (l.getD b 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- The bytes `init` leaves, made durable, are `initImg`. -/
theorem img_of_bytes (bs : List ByteG) (hl : bs.length = 16384)
    (h : ∀ b < 16384, (bs[b]?).map Prod.fst = some (initByte b)) :
    (bs.map (fun x => durB x.1)).map Prod.fst = initImg := by
  apply List.ext_getElem?
  intro b
  rw [List.map_map, List.getElem?_map]
  by_cases hb : b < 16384
  · have e := h b hb
    unfold initByte at e
    rw [getElem?_of_getD (by rw [initImg_length]; exact hb), ← e]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [initImg_length]; omega)]
    rfl

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

theorem DB.init.wp_proofC (hImage : DB.initImage.spec (GF := GF) (hG := hG))
    (hWG : os.File.WriteAt.specCrashILGR (GF := GF) (hG := hG))
    (hS1 : fdatasync.specI (GF := GF) (hG := hG)) (hS2 : fdatasync.specID (GF := GF) (hG := hG)) :
    DB.init.specC (GF := GF) (hG := hG) := by
  intro db f fd p c m xs dqf dqw hdb hc hns hsz hmaps
  wp_start as ⟨#Hos, #Hinv, #Hps, Hwa, Hf, Hfo, Hfd, Hm⟩
  wp_auto
  wp_apply hImage db DFrac.discard $$ [] as %sl ⟨-, Hsl, Hbcap⟩
  · iframe #
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave %Hbcw := ownSliceCap_wf _ _ $$ Hbcap
  have hslen : sl.len.toNat = 16384 := by
    have h1 := Hlen.1; have h2 := Hlen.2
    rw [initImg_length] at h1; simp only [sint.nat] at h1
    word
  wp_apply wp_slice_make2 (V := w8) $$ [] as %pg ⟨Hpg, Hpcap⟩
  · ipureintro; decide
  rw [show (zero_val w8 : w8) = W8 0 from rfl, show sint.nat (W64 4096 * W64 4) = 16384 from rfl]
  ihave %Hplen := ownSlice_len _ _ _ $$ Hpg
  ihave %Hpcw := ownSliceCap_wf _ _ $$ Hpcap
  have hpl : pg.len = W64 16384 := by
    have h1 := Hplen.1; rw [List.length_replicate] at h1; simp only [sint.nat] at h1; word
  have hsl : sl.len = W64 16384 := by word
  rw [hpl] at Hpcw
  rw [hsl] at Hbcw
  try wp_auto
  rw [show W64 4096 * W64 2 = W64 8192 from rfl, hpl]
  rw [ite_eq_left ⟨by decide, by decide, Hpcw.2⟩]
  try wp_auto
  rw [show W64 4096 * W64 2 = W64 8192 from rfl, hsl]
  rw [ite_eq_left ⟨by decide, by decide, Hbcw.2⟩]
  try wp_auto
  -- the copy of the freelist and root pages
  ihave Hpg : pg ↦* (List.replicate 8192 (W8 0) ++ List.replicate 8192 (W8 0)) $$ [Hpg]
  · rw [List.replicate_append_replicate]; iexact Hpg
  have hpr := halves_parts _ _ (List.length_replicate (n := 8192) (a := W8 0))
    (List.length_replicate (n := 8192) (a := W8 0))
  icases (ownSlice_slice (W64 8192) (W64 16384) pg (DFrac.own 1) _
    ⟨by decide, by decide, by rw [hpl]; decide⟩).1 $$ Hpg with ⟨HpA, HpB, HpC⟩
  rw [hpr.1, hpr.2.1, hpr.2.2]
  rw [initImg_split] at *
  have hsr := halves_parts _ _ metaBufs_length emptyPgs_length
  icases (ownSlice_slice (W64 8192) (W64 16384) sl (DFrac.own 1) _
    ⟨by decide, by decide, by rw [hsl]; decide⟩).1 $$ Hsl with ⟨HsA, HsB, HsC⟩
  rw [hsr.1, hsr.2.1, hsr.2.2]
  wp_apply wp_slice_copy (V := w8) _ _ _ _ (DFrac.own 1) $$ [HpB HsB] as %_n ⟨-, HpB, HsB⟩
  · iframe
  rw [copy_result _ emptyPgs_length]
  ihave Hpg := (ownSlice_slice (W64 8192) (W64 16384) pg (DFrac.own 1) initPages
    ⟨by decide, by decide, by rw [hpl]; decide⟩).2 $$ [HpA HpB HpC]
  · have hq := halves_parts _ _ (List.length_replicate (n := 8192) (a := W8 0)) emptyPgs_length
    unfold initPages
    rw [hq.1, hq.2.1, hq.2.2]
    iframe
  ihave Hsl := (ownSlice_slice (W64 8192) (W64 16384) sl (DFrac.own 1) _
    ⟨by decide, by decide, by rw [hsl]; decide⟩).2 $$ [HsA HsB HsC]
  · rw [hsr.1, hsr.2.1, hsr.2.2]
    iframe
  try wp_auto
  -- the first write: the freelist and root pages, the meta slots zero
  -- the first write: the freelist and root pages, the meta slots zero
  wp_apply wp_bWriteAtI hWG f fd p.path (DFrac.own 1) pg initPages (DFrac.own 1) (W64 0) (DFrac.own 1)
    (dbFd p.ino) p c hc m xs rfl rfl (by simp) (by simp) (by rw [initPages_length]; simp)
    (by rw [initPages_length]; decide) hmaps (fun b _ => by simpa using initPages_byte b)
    ⟨.inl fun b _ hb => by
        rw [show (W64 0).toNat = 0 from rfl, Nat.sub_zero, initPages_split, if_pos hb],
      fun b _ hb _ => by
        rw [show (W64 0).toNat = 0 from rfl, Nat.sub_zero, initPages_split, if_neg (by omega)]⟩ hns
    $$ [Hfo Hpg Hfd Hm] as %n %err ⟨Hfo, Hpg, Hfd, %Hne, %m1, %bs1, Hm, %H1⟩
  · iframe #
    rw [← fileOwn_eq]
    iframe
  obtain ⟨-, rfl⟩ := Hne
  obtain ⟨hm1m, hm1s, hb1l, hv1, -⟩ := H1
  rw [initPages_length, show (W64 0).toNat = 0 from rfl, Nat.zero_add,
    Nat.max_eq_right hsz] at hm1s
  try wp_auto
  -- pages 2 and 3 are `init`'s after the first write (the init ordering)
  have hpg1 : ∀ b, 8192 ≤ b → b < 16384 → (bs1[b]?).map Prod.fst = some (initByte b) := by
    intro b hb1 hb2
    have e := hv1 b (by rw [initPages_length]; omega)
    rw [show (W64 0).toNat + b = b by simp] at e
    rw [e, getElem?_of_getD (by rw [initPages_length]; omega), initPages_split, if_neg (by omega)]
  -- the first sync
  ihave Hfo : fileOwn f fd p.path (DFrac.own 1) $$ [Hfo]
  · rw [fileOwn_eq]; iexact Hfo
  wp_apply hS1 db f fd p c m1 bs1 dqf (DFrac.own 1) hc hns hm1s hpg1 $$ [Hf Hfo Hfd Hm]
    as %e2 ⟨Hf, Hfo, Hfd, %He2, Hm⟩
  · iframe #; iframe
  subst He2
  try wp_auto
  -- the second write: the two meta pages
  rw [show W64 4096 * W64 2 = W64 8192 from rfl]
  have hc8 : sint.Z (W64 8192) ≤ sint.Z sl.cap := by
    have h := Hbcw.2; rw [show sint.Z (W64 16384) = 16384 from rfl] at h
    rw [show sint.Z (W64 8192) = 8192 from rfl]; omega
  rw [ite_eq_left ⟨by decide, by decide, hc8⟩]
  try wp_auto
  have hfh := first_half _ (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2)) metaBufs_length
  icases (ownSlice_slice (W64 0) (W64 8192) sl (DFrac.own 1) _
    ⟨by decide, by decide, by rw [hsl]; decide⟩).1 $$ Hsl with ⟨HsA, HsB, HsC⟩
  rw [hfh.1, hfh.2]
  ihave Hfo : os.ownFile f fd p.path (DFrac.own 1) $$ [Hfo]
  · rw [← fileOwn_eq]; iexact Hfo
  wp_apply wp_bWriteAtI hWG f fd p.path (DFrac.own 1) _ (metaBuf (initMv 0) ++ metaBuf (initMv 1))
    (DFrac.own 1) (W64 0) (DFrac.own 1) (dbFd p.ino) p c hc m1.synced (bs1.map (fun x => durB x.1))
    rfl rfl (by simp) (by simp) (by rw [metaBufs_length]; simp)
    (by rw [metaBufs_length]; decide) (by rw [show m1.synced.maps = m1.maps from rfl]; exact hm1m)
    (fun b _ => by simpa using metaBufs_byte b)
    ⟨.inr ⟨by show 16384 ≤ m1.size; omega, fun b hb1 hb2 => by
        have hbl : b < bs1.length := by omega
        obtain ⟨y, hy⟩ : ∃ y, bs1[b]? = some y := ⟨_, List.getElem?_eq_getElem hbl⟩
        have e := hpg1 b hb1 hb2
        rw [hy] at e
        refine ⟨[(y.1, 0)], ?_, fun q hq => ?_⟩
        · rw [crashCands_lt _ rfl _ (by show b < m1.synced.size; show b < m1.size; omega),
            List.getElem?_map, hy]; rfl
        · simp only [List.mem_singleton] at hq; rw [hq]; exact Option.some.inj e⟩,
      fun b _ hb1 hb2 => by rw [metaBufs_length] at hb2; simp at hb2; omega⟩ hns
    $$ [Hfo HsB Hfd Hm] as %n2 %err2 ⟨Hfo, HsB, Hfd, %Hne2, %m2, %bs2, Hm, %H2⟩
  · iframe #
    iframe
  obtain ⟨-, rfl⟩ := Hne2
  obtain ⟨hm2m, hm2s, hb2l, hv2, ho2⟩ := H2
  rw [metaBufs_length, show (W64 0).toNat = 0 from rfl, Nat.zero_add,
    show m1.synced.size = m1.size from rfl, hm1s] at hm2s
  rw [metaBufs_length, show (W64 0).toNat = 0 from rfl] at hv2 ho2
  simp only [Nat.zero_add] at hv2 ho2
  have himg : ∀ b < 16384, (bs2[b]?).map Prod.fst = some (initByte b) := by
    intro b hb
    by_cases hb8 : b < 8192
    · rw [hv2 b hb8, getElem?_of_getD (by rw [metaBufs_length]; exact hb8)]
      have := metaBufs_byte b
      unfold initByte at this ⊢
      rw [initImg_split, getD_append_w8 (metaBuf (initMv 0) ++ metaBuf (initMv 1)) (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2)), metaBufs_length, if_pos hb8]
    · rw [ho2 b (.inr (by omega)), List.getElem?_map, Option.map_map]
      have e := hv1 b (by rw [initPages_length]; omega)
      rw [show (W64 0).toNat + b = b by simp] at e
      have e2 : (bs1[b]?).map (fun x => (durB x.1).1) = (bs1[b]?).map Prod.fst := by
        cases bs1[b]? <;> rfl
      rw [show ((fun x => x.1) ∘ fun (x : ByteG) => durB x.1) = fun x => (durB x.1).1 from rfl, e2, e,
        getElem?_of_getD (by rw [initPages_length]; omega)]
      congr 1
      unfold initPages initByte
      rw [initImg_split, getD_append_w8 (List.replicate 8192 (W8 0)) (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2)),
        getD_append_w8 (metaBuf (initMv 0) ++ metaBuf (initMv 1)) (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2)),
        List.length_replicate, metaBufs_length, if_neg hb8, if_neg hb8]
  try wp_auto
  -- the second sync
  ihave Hfo : fileOwn f fd p.path (DFrac.own 1) $$ [Hfo]
  · rw [fileOwn_eq]; iexact Hfo
  wp_apply hS2 db f fd p c m2 bs2 dqf (DFrac.own 1) hc hns hm2s himg $$ [Hf Hfo Hfd Hm]
    as %e3 ⟨Hf, Hfo, Hfd, %He3, Hm, Hb⟩
  · iframe #; iframe
  subst He3
  try wp_auto
  iapply HΦ
  iframe Hwa Hf Hfo Hfd
  isplitr
  · ipureintro; rfl
  iexists m2.synced, bs2.map (fun x => durB x.1)
  iframe Hm Hb
  ipureintro
  have hl2 : bs2.length = 16384 := hb2l.trans hm2s
  have hsy : m2.synced.size = m2.size := rfl
  have hmy : m2.synced.maps = m2.maps := rfl
  have himg2 := img_of_bytes bs2 hl2 himg
  have hlen : (bs2.map (fun x => durB x.1)).length = m2.synced.size := by
    rw [List.length_map, hsy, hb2l]
  rw [initImg_split] at himg2
  exact ⟨hmy.trans hm2m, hlen, himg2, rfl, rfl⟩

end proof

end bbolt
end EtcdGrove
end Perennial
