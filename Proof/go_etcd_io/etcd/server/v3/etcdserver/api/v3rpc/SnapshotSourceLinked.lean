/- Reading the integrity trailer and rewinding the source in copyAndVerifyDB. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCopyLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotTrailerLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [os.Assumptions]
variable {D : Data} {T : Nat} {digest : List w8 → List w8} {file : List w8}

/-- The returned slice has the trailer prefix and the original zeroes.
On success the rewind returns the file at offset zero, even for a short
read. On failure the file remains at the start of the trailer. -/
def sourceReadResult (src : Loc) (fd : w64) (path : GoString) (off : w64)
    (file : List w8) (sl : GoSlice) (n : w64) (err : GoInterface) : IProp GF :=
  iprop(osErrKnown err ∗ ∃ k : Nat,
    ⌜n = W64 k ∧ k ≤ 32 ∧
      (trailerBuffer file k = file.drop (file.length - 32) ↔
        (file.drop (file.length - 32)).drop k = List.replicate (32 - k) 0)⌝ ∗
    sl ↦* trailerBuffer file k ∗
    ((⌜err ≠ interface.nil ∧ k = 0⌝ ∗ os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src off) ∨
     (⌜err = interface.nil ∧ 0 < k⌝ ∗ ∀ Ψ : val → IProp GF,
        ▷ (os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src (W64 0) -∗
          Ψ (PairV #(W64 0) #GoInterface.nil)) -∗
        WP (App (App (Val (src @!! go.GoType.PointerType os.File.ty @!! go!"Seek"))
          (Val #(W64 0))) (Val #(W64 0))) {{ Ψ }})))

def readSourceAt (src : Loc) (fd : w64) (path : GoString) (r : OsFd) (off : w64)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG) (file : List w8) (sl : GoSlice) : IProp GF :=
  iprop(∀ Φ : val → IProp GF,
    ▷ (∀ (n : w64) (err : GoInterface), osFd fd (DFrac.own 1) r ∗ osMeta r.ino qm m ∗
       osBytes r.ino 0 qb bs ∗ sourceReadResult src fd path off file sl n err -∗ Φ (PairV #n #err)) -∗
    WP (App (Val (src @!! go.GoType.PointerType os.File.ty @!! go!"Read")) (Val #sl)) {{ Φ }})

/-- The freshly allocated byte slice is passed to Read exactly once.
The caller gets back the descriptor, metadata and source contents. -/
theorem RestoreInput.wp_makeReadRewind (s : RestoreInput D T digest file)
    (src : Loc) (fd : w64) (path : GoString) (r : OsFd) (off : w64)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG)
    (hfd : 0 ≤ fd.toInt) (hrd : r.readable = true)
    (hbs : bs.length = m.size) (he : bs.map Prod.fst = file) (hfit : file.length ≤ 0xffffffff000)
    (ho : off = W64 ((file.length - 32 : Nat) : Int)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ osInv (GF := GF) ∗
       os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src off ∗ osFd fd (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs }}
      (App (Val #(functions go.make2 [go.GoType.SliceType go.byte])) (Val #(W64 32)))
    {{ (sl : GoSlice), RET #sl; readSourceAt src fd path r off qm qb m bs file sl }} := by
  iintro %Ψ ⟨#Hio, #Hinv, Hs, Ho, Hfd, Hm, Hb⟩ HΨ
  wp_apply (wp_slice_make2 (V := w8) (W64 32)) as %sl ⟨Hsl, -⟩
  · ipureintro; decide
  iapply HΨ
  iunfold readSourceAt
  iintro %Φ HΦ
  wp_apply (s.wp_readTrailerExact src fd path r sl qm qb m bs off hfd hrd hbs he hfit ho)
    $$ [Hs Ho Hsl Hfd Hm Hb] as %n %err ⟨Hs, Hfd, Hm, Hb, Herr, %k, %hk, Ho, Hsl⟩
  · iframe; iframe #
  iapply HΦ
  iframe Hfd Hm Hb
  iunfold sourceReadResult
  iframe Herr
  iexists k
  iframe Hsl
  isplitr
  · ipureintro
    refine ⟨hk.1, hk.2.1, ?_⟩
    have hm := s.trailerBuffer_matches_iff k hk.2.1
    rw [← s.digestMatches] at hm
    exact hm
  by_cases herr : err = interface.nil
  · iright
    isplitr
    · ipureintro; exact ⟨herr, hk.2.2.mp herr⟩
    iintro %Ξ HΞ
    iapply (os.File.Seek.wp_proofStart src fd path (DFrac.own 1) (off + W64 k) (W64 0)
      hfd (by decide) (by decide)) $$ [Hs Ho] HΞ
    iframe Hs Ho
  · ileft
    have h0 : k = 0 := by have := mt hk.2.2.mpr herr; omega
    subst k
    isimp only [show off + W64 ((0 : Nat) : Int) = off by word] at Ho
    iframe Hs Ho
    ipureintro; exact ⟨herr, rfl⟩

/-- Seek to the trailer, make the 32-byte slice, read into it and
rewind on success. A failed initial seek retains the original offset.
A successful rewind supplies the source resources for wp_copyImage. -/
theorem RestoreInput.wp_seekReadRewind (s : RestoreInput D T digest file)
    (src : Loc) (fd : w64) (path : GoString) (r : OsFd) (o : w64)
    (qm qb : DFrac) (m : OsMeta) (bs : List ByteG)
    (hfd : 0 ≤ fd.toInt) (hrd : r.readable = true)
    (hbs : bs.length = m.size) (he : bs.map Prod.fst = file) (hfit : file.length ≤ 0xffffffff000) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ osInv (GF := GF) ∗
       os.ownFile src fd path (DFrac.own 1) ∗ os.ownOff src o ∗ osFd fd (DFrac.own 1) r ∗
       osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs }}
      (App (App (Val (src @!! go.GoType.PointerType os.File.ty @!! go!"Seek"))
        (Val #(W64 (-32)))) (Val #(W64 2)))
    {{ (off : w64) (err : GoInterface), RET (PairV #off #err);
       (⌜err ≠ interface.nil⌝ ∗ osErrKnown err ∗ os.ownFile src fd path (DFrac.own 1) ∗
         os.ownOff src o ∗ osFd fd (DFrac.own 1) r ∗ osMeta r.ino qm m ∗ osBytes r.ino 0 qb bs) ∨
       (⌜err = interface.nil ∧ off = W64 ((file.length - 32 : Nat) : Int)⌝ ∗
         ∀ Ψ : val → IProp GF,
           ▷ (∀ sl : GoSlice, readSourceAt src fd path r off qm qb m bs file sl -∗ Ψ #sl) -∗
           WP (App (Val #(functions go.make2 [go.GoType.SliceType go.byte]))
             (Val #(W64 32))) {{ Ψ }}) }} := by
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  iintro %Φ ⟨#Hio, #Hinv, Hs, Ho, Hfd, Hm, Hb⟩ HΦ
  wp_apply (s.wp_seekTrailer src fd path r o qm m hfd (hbs.symm.trans hl) hfit)
    $$ [Hs Ho Hfd Hm] as %off %err ⟨Hs, Hfd, Hm, Hr⟩
  · iframe Hinv Hs Ho Hfd Hm
  iapply HΦ
  icases Hr with (⟨%herr, Ho, Herr⟩ | ⟨%herr, Ho⟩)
  · ileft
    iframe %herr Herr Hs Ho Hfd Hm Hb
  iright
  iframe %herr
  iintro %Ψ HΨ
  iapply (s.wp_makeReadRewind src fd path r off qm qb m bs hfd hrd hbs he hfit herr.2)
    $$ [Hs Ho Hfd Hm Hb] HΨ
  iframe; iframe #

end Perennial.EtcdGrove.backend.SnapshotPipe
