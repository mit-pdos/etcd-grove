/- The restored database lives at the child named db of the clean snapshot directory. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Spec.path.filepath.Join

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode Fs
open go_etcd_io.etcd.etcdutl.v3.snapshot

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [go_etcd_io.etcd.etcdutl.v3.snapshot.Assumptions]

theorem v3Manager.outDbPath.wp_proof
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (s : Loc) (snap : GoString) (hc : filepath.CleanAbs snap) (hlen : snap.length < 2 ^ 60) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.etcdutl.v3.snapshot ∗
        s.[v3Manager, go!"snapDir"] ↦ snap }}
      (App (Val (s @!! go.GoType.PointerType v3Manager.ty @!! go!"outDbPath")) (Val #()))
    {{ RET #(child snap go!"db"); s.[v3Manager, go!"snapDir"] ↦ snap }} := by
  wp_start as Hsnap
  wp_auto
  wp_apply wp_slice_literal (V := GoString) [snap, go!"db"]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_Join _ [snap, go!"db"] (DFrac.own 1)
    (by simp [_root_.Perennial.strings.joinMax]; omega) $$ [$Hsl] as %p ⟨%hp, -⟩
  rw [WalFs.join_child hc (by decide : NameOk go!"db")] at hp
  subst p
  iapply HΦ
  iexact Hsnap

end Perennial.EtcdGrove.restore
