/- Reading the integrity trailer and rewinding the source in copyAndVerifyDB. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCopyLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotTrailerLinked
public import Proof.io.ReadFull

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [os.Assumptions]
variable {D : Data} {T : Nat} {digest : List w8 → List w8} {file : List w8}

/-- The stream starts with the prefix before the trailer. Its length is
the file offset, so each short read extends the same prefix. -/
private def sourcePrefix (src : Loc) (fd : w64) (path : GoString) (r : OsFd)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG) (file pre : List w8) : IProp GF :=
  iprop(⌜pre <+: file⌝ ∗ os.ownFile src fd path (DFrac.own 1) ∗
    os.ownOff src (W64 pre.length) ∗ osFd fd (DFrac.own 1) r ∗ osMeta r.ino qm m ∗
    osBytes r.ino 0 qb bs)

/-- With no filesystem errors a non-nil Read result is possible only at EOF. -/
private theorem sourceStream (src : Loc) (fd : w64) (path : GoString) (r : OsFd)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG) (eof : GoInterface)
    (hfd : 0 ≤ fd.toInt) (hrd : r.readable = true)
    (hbs : bs.length = m.size) (he : bs.map Prod.fst = file) (hne : FsNoErr)
    (hty : _root_.Perennial.io.ptrTyped eof) :
    osInv (GF := GF) ∗ globalAddr _root_.Perennial.io.EOF ↦□ eof ⊢
    io.readerStream ⟨go.GoType.PointerType os.File.ty, #src⟩
      (sourcePrefix src fd path r qm qb m bs file) (fun pre _ => iprop(⌜file.length ≤ pre.length⌝)) := by
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  iintro ⟨#Hi, #HE⟩
  iunfold io.readerStream
  imodintro
  iintro %pre %p %xs
  imodintro
  iintro %Φ ⟨%hbound, HS, Hp⟩ HΦ
  iunfold sourcePrefix at HS
  icases HS with ⟨%hp, Hsrc, Ho, Hfd, Hm, Hb⟩
  have ho : (W64 (pre.length : Int)).toNat = pre.length := by word
  have hoi : (W64 (pre.length : Int)).toInt = pre.length := by word
  wp_apply os.File.Read.wp_proofEof src fd path (DFrac.own 1) p xs (W64 pre.length)
    (DFrac.own 1) qm qb r m bs eof hfd hrd (by rw [hoi]; omega) hbs (by rw [hoi]; omega)
    $$ [Hsrc Ho Hp Hfd Hm Hb] as %n %err ⟨Hsrc, Hfd, Hm, Hb, %k, %hk, Hp, Ho, Herr⟩
  · iframe; iframe #
  rw [ho, hl] at hk
  obtain ⟨rfl, hk, hleft⟩ := hk
  have hlen : ((file.drop pre.length).take k).length = k := by
    rw [List.length_take, List.length_drop]; omega
  have hpre : pre ++ (file.drop pre.length).take k = file.take (pre.length + k) := by
    rw [List.take_add, ← List.prefix_iff_eq_take.1 hp]
  have hoff : W64 (pre.length : Int) + W64 (k : Int) =
      W64 ((pre ++ (file.drop pre.length).take k).length : Int) := by
    rw [List.length_append, hlen]; word
  iapply HΦ
  iexists (file.drop pre.length).take k
  rw [he, ho, hlen, hoff]
  iframe Hp
  isplitr
  · ipureintro; exact ⟨by word, hk⟩
  isplitl [Herr]
  · icases Herr with (%herr | %herr | ⟨%hbad, -⟩)
    · rw [herr.1]; iapply io.errAt_nil
    · rw [herr.2.2.2]
      iunfold io.errAt
      isplitr
      · iright; imodintro; ipureintro
        have := herr.2.2.1
        rw [List.length_append]; omega
      ipureintro; exact hty
    · exact (hbad.2 (FsNoErr.on hne)).elim
  iunfold sourcePrefix
  iframe Hsrc Ho Hfd Hm Hb
  ipureintro; rw [hpre]; exact List.take_prefix _ _

/-- After allocation the ReadFull call must fill the whole slice. The
following Seek restores the source to offset zero for the database copy. -/
def readSourceAt (src : Loc) (fd : w64) (path : GoString) (r : OsFd)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG) (file : List w8) (sl : GoSlice) : IProp GF :=
  iprop(∀ Φ : val → IProp GF,
    ▷ (osFd fd (DFrac.own 1) r ∗ osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs ∗
       sl ↦* file.drop (file.length - 32) ∗
       (∀ Ψ : val → IProp GF,
        ▷ (os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src (W64 0) -∗
          Ψ (PairV #(W64 0) #GoInterface.nil)) -∗
        WP (App (App (Val (src @!! go.GoType.PointerType os.File.ty @!! go!"Seek"))
          (Val #(W64 0))) (Val #(W64 0))) {{ Ψ }}) -∗ Φ (PairV #(W64 32) #GoInterface.nil)) -∗
    WP (App (App (Val (@! _root_.Perennial.io.ReadFull))
      (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #src))) (Val #sl)) {{ Φ }})

theorem RestoreInput.wp_makeReadRewind (s : RestoreInput D T digest file)
    (src : Loc) (fd : w64) (path : GoString) (r : OsFd) (off : w64)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG)
    (hfd : 0 ≤ fd.toInt) (hrd : r.readable = true)
    (hbs : bs.length = m.size) (he : bs.map Prod.fst = file)
    (ho : off = W64 ((file.length - 32 : Nat) : Int)) (hne : FsNoErr) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ osInv (GF := GF) ∗
       os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src off ∗ osFd fd (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs }}
      (App (Val #(functions go.make2 [go.GoType.SliceType go.byte])) (Val #(W64 32)))
    {{ (sl : GoSlice), RET #sl; readSourceAt src fd path r qm qb m bs file sl }} := by
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  have h32 : 32 ≤ file.length := by have := s.hasChecksum; omega
  let pre := file.take (file.length - 32)
  have hpre : pre.length = file.length - 32 := by unfold pre; rw [List.length_take]; omega
  iintro %Ψ ⟨#Hio, #Hinv, Hs, Ho, Hfd, Hm, Hb⟩ HΨ
  iapply Fs.wp_osMeta_size _ _ rfl r.ino qm m $$ Hm
  iintro %hmax Hm
  have hfit : file.length ≤ 0xffffffff000 := by rw [← hl, hbs]; exact hmax
  wp_apply (wp_slice_make2 (V := w8) (W64 32)) as %sl ⟨Hsl, -⟩
  · ipureintro; decide
  iapply HΨ
  iunfold readSourceAt
  iintro %Φ HΦ
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, #HE, #HU, -⟩
  iunfold errors.newVar at HE
  iunfold errors.newVar at HU
  icases HE with ⟨%xe, #HE, -⟩
  icases HU with ⟨%xu, #HU, -⟩
  ihave #Hr := sourceStream src fd path r qm qb m bs _ hfd hrd hbs he hne
    (by intro ii T h _; cases h; exact ⟨xe, rfl⟩) $$ [$Hinv $HE]
  ihave Hread := io.ReadFull.wp_proof _ _ _ pre sl (List.replicate 32 0) _ _ $$ Hr
  iapply Hread $$ [Hs Ho Hfd Hm Hb Hsl]
  · iframe Hio HE HU Hsl
    isplitr
    · ipureintro; rw [List.length_replicate]; omega
    iunfold sourcePrefix
    rw [ho, hpre]
    iframe Hs Ho Hfd Hm Hb
    ipureintro; exact List.take_prefix _ _
  inext
  iintro %n %err ⟨%ys, %hy, #Hres, Hsl, HS⟩
  iunfold sourcePrefix at HS
  icases HS with ⟨%hp, Hs, Ho, Hfd, Hm, Hb⟩
  iunfold io.readFullRes at Hres
  icases Hres with (%hok | ⟨%e, %hshort, %hend⟩)
  rotate_left
  · rw [List.length_replicate] at hshort
    rw [List.length_append] at hend
    omega
  obtain ⟨hylen, rfl⟩ := hok
  rw [List.length_replicate] at hylen
  have hn : n = W64 32 := by have := hy.1; word
  have hwhole : pre ++ ys = file := hp.eq_of_length (by rw [List.length_append]; omega)
  have htrailer : ys = file.drop (file.length - 32) := by
    have hd := congrArg (List.drop pre.length) hwhole
    rw [List.drop_left, hpre] at hd
    exact hd
  rw [hn, hylen, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil,
    hwhole, htrailer]
  iapply HΦ
  iframe Hfd Hm Hb Hsl
  iintro %Ξ HΞ
  iapply (os.File.Seek.wp_proofStart src fd path (DFrac.own 1) (W64 file.length) (W64 0)
    hfd (by decide) (by decide)) $$ [Hs Ho] HΞ
  iframe Hs Ho

/-- Seek to the last 32 bytes and expose the allocation, ReadFull and
rewind calls in the order used by copyAndVerifyDB. -/
theorem RestoreInput.wp_seekReadRewind [go.BasicIntoValInj] (s : RestoreInput D T digest file)
    (src : Loc) (fd : w64) (path : GoString) (r : OsFd) (o : w64)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG)
    (hfd : 0 ≤ fd.toInt) (hrd : r.readable = true)
    (hbs : bs.length = m.size) (he : bs.map Prod.fst = file) (hne : FsNoErr) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ osInv (GF := GF) ∗
       os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src o ∗ osFd fd (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs }}
      (App (App (Val (src @!! go.GoType.PointerType os.File.ty @!! go!"Seek"))
        (Val #(W64 (-32)))) (Val #(W64 2)))
    {{ RET (PairV #(W64 ((file.length - 32 : Nat) : Int)) #GoInterface.nil);
       ∀ Ψ : val → IProp GF,
         ▷ (∀ sl : GoSlice, readSourceAt src fd path r qm qb m bs file sl -∗ Ψ #sl) -∗
         WP (App (Val #(functions go.make2 [go.GoType.SliceType go.byte]))
           (Val #(W64 32))) {{ Ψ }} }} := by
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  iintro %Φ ⟨#Hio, #Hinv, Hs, Ho, Hfd, Hm, Hb⟩ HΦ
  wp_apply (s.wp_seekTrailer src fd path r o qm m hfd (hbs.symm.trans hl) hne)
    $$ [Hs Ho Hfd Hm] as %off %err ⟨Hs, Hfd, Hm, %h, Ho⟩
  · iframe Hinv Hs Ho Hfd Hm
  obtain ⟨rfl, rfl⟩ := h
  iapply HΦ
  iintro %Ψ HΨ
  iapply (s.wp_makeReadRewind src fd path r _ qm qb m bs hfd hrd hbs he rfl hne)
    $$ [Hs Ho Hfd Hm Hb] HΨ
  iframe; iframe #

end Perennial.EtcdGrove.backend.SnapshotPipe
