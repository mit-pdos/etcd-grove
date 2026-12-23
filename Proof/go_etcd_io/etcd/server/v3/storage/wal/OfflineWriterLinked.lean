/- During offline restore, the same preallocated file receives a series of
writes and fdatasyncs. Each new write starts at the end of the accepted
prefix. This lets us reuse the file writer on the remaining space without
claiming that an intervening fdatasync was itself a write. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutHdr
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PreSync

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalFs

private theorem streamTake {m0 m : OsMeta} {o : Nat} {xs ys : List ByteG} {out : List w8}
    (h : os.StreamOk m0 o xs out m ys) : (ys.take out.length).map Prod.fst = out := by
  obtain ⟨-, -, -, -, -, hol, hyl, hin, -⟩ := h
  apply List.ext_getElem
  · simp; omega
  intro i hi hi'
  have hiy : i < ys.length := by omega
  rw [List.getElem_map, List.getElem_take]
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hiy,
    Option.getD_some] using (hin i hi').1

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [HasExt Fs.fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

def os.offlineFileW (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd)
    (size : Nat) (out : List w8) : IProp GF :=
  iprop(∃ (m : OsMeta) (ys : List ByteG),
    ⌜m.size = size ∧ m.maps = ∅ ∧ m.cut = none ∧ m.lo ≤ m.size ∧ ys.length = size ∧
      out.length ≤ size ∧ (ys.take out.length).map Prod.fst = out⌝ ∗
    os.ownFile f fd name dqf ∗ osFd fd dq d ∗ os.ownOff f (W64 (out.length : Int)) ∗
    osMeta d.ino (DFrac.own 1) m ∗ osBytes d.ino 0 (DFrac.own 1) ys ∗ osInv)

def os.offlineFileS (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd)
    (size : Nat) (out : List w8) : IProp GF :=
  iprop(∃ (m : OsMeta) (ys : List ByteG),
    ⌜m.size = size ∧ m.maps = ∅ ∧ m.cut = none ∧ m.lo ≤ m.size ∧ ys.length = size ∧
      out.length ≤ size ∧ (ys.take out.length).map Prod.fst = out⌝ ∗
    os.ownFile f fd name dqf ∗ osFd fd dq d ∗ os.ownOff f (W64 (out.length : Int)) ∗
    osMeta d.ino (DFrac.own 1) m.synced ∗
    osBytes d.ino 0 (DFrac.own 1) (ys.map (fun x => durB x.1)) ∗ osInv)

theorem os.offlineFileW_resume (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd)
    (size : Nat) (out : List w8) :
    os.offlineFileS (GF := GF) f fd name dqf dq d size out ⊢
      os.offlineFileW f fd name dqf dq d size out := by
  unfold os.offlineFileS os.offlineFileW
  iintro ⟨%m, %ys, %hok, Hf, Hfd, Ho, Hm, Hb, #Hinv⟩
  obtain ⟨hs, hm, hc, -, hy, hl, hp⟩ := hok
  iexists m.synced, ys.map (fun x => durB x.1)
  iframe; iframe #
  ipureintro
  refine ⟨hs, hm, ?_, ?_, by simpa using hy, hl, ?_⟩
  · simp [OsMeta.synced, hc]
  · simp [OsMeta.synced]
  · rw [← List.map_take, List.map_map]; exact hp

theorem os.offlineFileW_start (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd)
    (m0 : OsMeta) (xs0 : List ByteG) (out : List w8) (size : Nat) (hsize : m0.size = size)
    (hmaps : m0.maps = ∅) (hcut : m0.cut = none) (hlen : out.length ≤ size) :
    os.fileS (GF := GF) f fd name dqf dq d m0 xs0 out ⊢
      os.offlineFileW f fd name dqf dq d size out := by
  unfold os.fileS
  iintro ⟨%m, %ys, %hok, Hf, Hfd, Ho, Hm, Hb, #Hinv⟩
  iapply os.offlineFileW_resume
  iunfold os.offlineFileS
  iexists m, ys
  rw [Nat.zero_add]
  iframe; iframe #
  ipureintro
  have hs := metaChain_size hok.2.1 (Nat.zero_le _)
  refine ⟨by omega, hok.2.2.2.1.trans hmaps, (metaChain_cut hok.2.1).trans hcut, hok.2.2.1,
    ?_, hlen, streamTake hok⟩
  have := hok.2.2.2.2.2.2.1
  omega

omit [GoGlobalContext] [go.Semantics] in
private theorem bytesSplit (i : Ino) (ys : List ByteG) (n : Nat) (hn : n ≤ ys.length) :
    osBytes (GF := GF) i 0 (DFrac.own 1) ys ⊢
      osBytes i 0 (DFrac.own 1) (ys.take n) ∗ osBytes i n (DFrac.own 1) (ys.drop n) := by
  conv => lhs; rw [← List.take_append_drop n ys]
  unfold osBytes
  iintro H
  ihave ⟨H1, H2⟩ := (bytesG_append _ _ _ _ _ _).1 $$ H
  rw [List.length_take, Nat.min_eq_left hn, Nat.zero_add]
  iframe

omit [GoGlobalContext] [go.Semantics] in
private theorem bytesJoin (i : Ino) (xs ys : List ByteG) (n : Nat) (hn : xs.length = n) :
    osBytes (GF := GF) i 0 (DFrac.own 1) xs ∗ osBytes i n (DFrac.own 1) ys ⊢
      osBytes i 0 (DFrac.own 1) (xs ++ ys) := by
  unfold osBytes
  iintro ⟨H1, H2⟩
  iapply (bytesG_append _ _ _ _ _ _).2
  rw [hn, Nat.zero_add]
  iframe

variable [Fs.FsSemOk] [go.BasicIntoValInj] [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem os.File.writerStreamOffline (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac)
    (d : OsFd) (size lim : Nat) (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true)
    (hlim : lim ≤ size) (hsize : size < maxBytes) :
    osInv (GF := GF) ⊢ io.writerStreamPNE (os.fileWi f) (fun ys => ys.length ≤ lim)
      (os.offlineFileW f fd name dqf dq d size) (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) := by
  iintro #Hinv
  unfold io.writerStreamPNE
  iintro !> %out %p %xs %dqp %hok %hne
  iintro !> %Φ ⟨HW, Hp⟩ HΦ
  iunfold os.offlineFileW at HW
  icases HW with ⟨%m, %ys, %h, Hf, Hfd, Ho, Hm, Hb, -⟩
  obtain ⟨hs, hm, hc, hlo, hy, hl, hp⟩ := h
  have hb : out.length + xs.length ≤ lim := by simpa using hok
  have hlen : (ys.take out.length).length = out.length := by simp; omega
  icases bytesSplit d.ino ys out.length (by omega) $$ Hb with ⟨Hprefix, Htail⟩
  ihave HW := os.fileW_start f fd name dqf dq d m out.length (ys.drop out.length)
    hlo (by omega) (by simp [hy, hs]) $$ [Hf Hfd Ho Hm Htail]
  · iframe
  ihave #Hw := os.File.writerStream walfs.os.File.wp_WriteAtLong f fd name dqf dq d m out.length
    (ys.drop out.length) xs.length hfd hwr hm (by unfold maxBytes at hsize; omega) $$ Hinv
  iunfold io.writerStream at Hw
  iapply Hw $$ %([] : List w8) %p %xs %dqp %(by simp) [$HW $Hp]
  iintro !> %n %err ⟨Hp, Hr⟩
  iapply HΦ
  iframe Hp
  icases Hr with (⟨%he, HW⟩ | ⟨%he, #Hek, HB⟩)
  · ileft
    isplitr
    · ipureintro; exact he
    iunfold os.fileW at HW
    icases HW with ⟨%m', %zs, %hok', Hf, Hfd, Ho, Hm, Hb⟩
    simp only [List.nil_append] at hok'
    have hs' := metaChain_size hok'.2.1 (by omega)
    have hzl := hok'.2.2.2.2.2.2.1
    ihave Hb := bytesJoin d.ino (ys.take out.length) zs out.length hlen $$ [Hprefix Hb]
    · iframe
    iunfold os.offlineFileW
    iexists m', ys.take out.length ++ zs
    simp only [List.length_append, List.nil_append]
    iframe; iframe #
    ipureintro
    refine ⟨by omega, hok'.2.2.2.1.trans hm, (metaChain_cut hok'.2.1).trans hc, hok'.2.2.1,
      by omega, by omega, ?_⟩
    rw [List.take_append, List.take_of_length_le (by omega), hlen, Nat.add_sub_cancel_left,
      List.map_append, hp, streamTake hok']
  · iright
    isplitr
    · ipureintro; exact he
    iframe Hek
    iunfold os.fileB at HB
    icases HB with ⟨%o', %m', %zs, -, -, -, -, (⟨%hx, -, -⟩ | ⟨%j, %A, %E, %ws, %hw, -, -, -, -⟩)⟩
    · exact absurd hx hne
    ipureintro
    simp only [List.length_nil, Nat.add_zero] at hw
    exact hw.2.2.2.2.resolve_right (by omega)

end Perennial.EtcdGrove
