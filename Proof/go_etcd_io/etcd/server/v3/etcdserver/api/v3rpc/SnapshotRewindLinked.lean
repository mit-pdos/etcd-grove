/- Rewind the truncated output, copy its contents to the supplied hash
implementation and relate Sum(nil) to the trailer. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotHashLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [os.Assumptions]
variable {D : Data} {T : Nat} {digest : List w8 → List w8} {file : List w8}

/-- A failed copy returns the original image and the consumed prefix.
A successful copy permits Sum(nil) and recovery of the bbolt image. -/
def hashImageResult (D : Data) (file : List w8) (i : Ino)
    (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF)
    (n : w64) (err : GoInterface) : IProp GF :=
  iprop((⌜err ≠ interface.nil⌝ ∗ copiedImage i (file.take (file.length - 32)) ∗
      ∃ j : Nat, ⌜j ≤ file.length - 32 ∧ n = W64 j⌝ ∗ hashState h (file.take j)) ∨
    (⌜err = interface.nil ∧ n = W64 ((file.length - 32 : Nat) : Int)⌝ ∗
      ∀ Ψ : val → IProp GF,
        ▷ (∀ sl : GoSlice, sl ↦* file.drop (file.length - 32) ∗
          hashState h (file.take (file.length - 32)) ∗ bbolt.fileHoldsM i D -∗ Ψ #sl) -∗
        WP (App (Val #(methods h.ty go!"Sum" h.v)) (Val #slice.nil)) {{ Ψ }}))

/-- The old offset after Truncate may be beyond the new end. SeekStart
resets it before the hasher is constructed. The caller supplies a fresh
state and contracts for the chosen implementation at that point. -/
theorem RestoreInput.wp_rewindHashSum [go.BasicIntoValInj] (s : RestoreInput D T digest file)
    (db : Loc) (fd : w64) (name : GoString) (d : OsFd) (off : w64)
    (hfd : 0 ≤ fd.toInt) (hrd : d.readable = true) :
    {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
       os.ownFile db fd name (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗ os.ownOff db off ∗
       copiedImage d.ino (file.take (file.length - 32)) ∗ ⧖ T }}
      (App (App (Val (db @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #(W64 0)))
        (Val #(W64 0)))
    {{ RET (PairV #(W64 0) #GoInterface.nil);
       ∀ (h : GoInterfaceOk) (hashState : GoInterfaceOk → List w8 → IProp GF) (Φ : val → IProp GF),
         ⌜go.typeSetContains h.ty _root_.Perennial.syscall.Conn.ty = false⌝ -∗
         ⌜go.typeSetContains h.ty _root_.Perennial.io.ReaderFrom.ty = false⌝ -∗
         hashWrite h hashState -∗ hashSum h hashState digest -∗ hashState h [] -∗
         ▷ (∀ (n : w64) (err : GoInterface), os.ownFile db fd name (DFrac.own 1) ∗
           osFd fd (DFrac.own 1) d ∗ os.ownOff db n ∗ osErrKnown err ∗
           hashImageResult D file d.ino h hashState n err -∗ Φ (PairV #n #err)) -∗
         WP (App (App (Val (@! _root_.Perennial.io.Copy)) (Val #(GoInterface.ok h)))
           (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #db))) {{ Φ }} }} := by
  have hl : (file.take (file.length - 32)).length = file.length - 32 := by
    rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
  iintro %Ψ ⟨#Hinv, #Hos, Hd, Hfd, Ho, Himg, HT⟩ HΨ
  iunfold copiedImage at Himg
  icases Himg with ⟨%m, %xs, %hx, Hm, Hb⟩
  iapply Fs.wp_osMeta_size _ _ rfl d.ino _ m $$ Hm
  iintro %hmax Hm
  have hmap : file.length - 32 ≤ bbolt.boltMaxMapSize := by
    rw [← hl, ← hx.2.2, List.length_map, ← hx.2.1]
    exact Nat.le_trans hmax (by decide)
  have hfit := Nat.lt_of_le_of_lt hmap (show bbolt.boltMaxMapSize < 2 ^ 61 by decide)
  ihave Himg : copiedImage d.ino (file.take (file.length - 32)) $$ [Hm Hb]
  · iunfold copiedImage
    iexists m, xs
    iframe %hx Hm Hb
  wp_apply os.File.Seek.wp_proofStart db fd name (DFrac.own 1) off (W64 0)
    hfd (by decide) (by decide) $$ [$Hd $Ho] as ⟨Hd, Ho⟩
  iapply HΨ
  iintro %h %hashState %Φ %hsc %hrf #Hwrite #Hsum HW HΦ
  wp_apply (io.Copy.wp_proofHashImage h hashState db fd name d (file.take (file.length - 32))
    hsc hrf hrd hfd (by omega)) $$ [HW Hd Hfd Ho Himg]
    as %n %err ⟨Hd, Hfd, Ho, Himg, Herr, %j, %hj, HW⟩
  · iframe Hinv Hos Hwrite HW Hd Hfd Ho Himg
  iapply HΦ
  iframe Hd Hfd Ho Herr
  iunfold hashImageResult
  rw [hl] at hj
  isimp only [List.take_take, Nat.min_eq_left hj.1] at HW
  by_cases he : err = interface.nil
  · iright
    have hj' := hj.2.2 he
    subst j
    isplitr
    · ipureintro; exact ⟨he, hj.2.1⟩
    iintro %Ξ HΞ
    iapply (s.wp_sumImage d.ino h hashState hmap) $$ [HW Himg HT] HΞ
    iframe Hsum HW Himg HT
  · ileft
    iframe %he Himg
    iexists j
    iframe HW
    ipureintro; exact ⟨hj.1, hj.2.1⟩

end Perennial.EtcdGrove.backend.SnapshotPipe
