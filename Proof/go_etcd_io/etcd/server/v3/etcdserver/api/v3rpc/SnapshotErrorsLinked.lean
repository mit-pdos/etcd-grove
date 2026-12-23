/- The two errors.Is tests after ReadFull and the input to togRPCError
in Maintenance.Snapshot. Both tests compare pointer errors. -/
module

public import Proof.io.PipeReadLeafLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
import Proof.errors.ErrIsTerm

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode
open io.PipeExact

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.errors.Assumptions]

theorem readLeaf_srvErrIs (err : GoInterface) :
    readLeaf (GF := GF) err ⊢ v3rpc.srvErrIs err := by
  iintro #He
  iunfold readLeaf at He
  icases He with ⟨%x, %m, %he, #Hm⟩
  subst err
  iapply v3rpc.srvErrIs_of_applyErrIs _ (by simp [interface.mkOk])
  iapply applyErrIs_leaf _ (errorString_errLeaf x)
  iunfold errMsgOk
  iexists m
  iexact Hm

theorem wp_Is_readLeaf (err target : GoInterface)
    (ht : ∀ tii, target = interface.ok tii → _root_.Perennial.errors.IsPointerError tii) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.errors ∗ readLeaf err }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #err)) (Val #target))
    {{ RET #(decide (err = target)); True }} := by
  iintro %Φ ⟨#Hi, #He⟩ HΦ
  iunfold readLeaf at He
  icases He with ⟨%x, %m, %he, -⟩
  subst err
  obtain ⟨hp, hleaf, hIs⟩ := EtcdGrove.errorString_leaf x
  iapply (_root_.Perennial.errors.wp_Is_leaf _ target hleaf hIs ht
    (_root_.Perennial.errors.treeTyped_pointer _ target hp)) $$ Hi HΦ

/-- Both comparisons are available even if the first one short-circuits. -/
def checks (err target : GoInterface) : IProp GF :=
  iprop({{ isPkgInit (PROP := IProp GF) pkg_id.errors }}
      (App (App (Val (@! _root_.Perennial.errors.Is)) (Val #err)) (Val #target))
    {{ RET #(decide (err = target)); True }})

variable [_root_.Perennial.io.Assumptions]

theorem readFull_cases (eof ueof : GoInterface) (r ys : List w8) (n : Nat) (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗
      globalAddr _root_.Perennial.io.EOF ↦□ eof ∗
      globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ueof ∗
      io.readFullRes (fun _ => readLeaf) eof ueof r ys n err ⊢
      ⌜err = interface.nil⌝ ∨ (v3rpc.srvErrIs err ∗ checks err eof ∗ checks err ueof) := by
  iintro ⟨#Hi, #Heof, #Hu, #Hr⟩
  icases readFull_leaf eof ueof r ys n err $$ [$Hi $Hu $Hr] with (%h | #He)
  · ileft; ipureintro; exact h
  iright
  ihave #Hs := readLeaf_srvErrIs err $$ He
  iframe Hs
  ihave #Hinit := _root_.Perennial.io.isInit_access $$ Hi
  icases Hinit with ⟨-, -, -, -, #H0, #H1, -⟩
  iunfold _root_.Perennial.errors.newVar at H0 H1
  icases H0 with ⟨%x, #Hg, -⟩
  icases H1 with ⟨%y, #Hg', -⟩
  icombine Heof Hg gives %hx
  icombine Hu Hg' gives %hy
  subst eof ueof
  unfold checks
  isplitr
  · iintro %Φ !> #Hinit' HΦ
    iapply wp_Is_readLeaf err _ (errorString_ptr x) $$ [$Hinit' $He] HΦ
  iintro %Φ !> #Hinit' HΦ
  iapply wp_Is_readLeaf err _ (errorString_ptr y) $$ [$Hinit' $He] HΦ

end Perennial.EtcdGrove.backend.SnapshotPipe
