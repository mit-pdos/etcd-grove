/- The restore destination already exists. Its directory claim rules
out a failed Stat when the filesystem cannot fail on that path. -/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.os.StatNE

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] [go.BasicIntoValInj]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [os.Assumptions] [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

theorem wp_ExistDir (d : GoString) (R : Roots) (j : Ino) (qp : Qp)
    (hne : FsNoErr) (hfit : PathFits d) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
        osInv ∗ osSharedInv R ∗ osPathS R d (.own qp) j ∗ osCallPerm (callKey R d) 1 }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #d))
    {{ RET #true; osPathS R d (.own qp) j ∗ osCallPerm (callKey R d) 1 }} := by
  have hEx := go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.wp_proof (GF := GF) d
    iprop(osInv ∗ osSharedInv R ∗ osPathS R d (.own qp) j ∗ osCallPerm (callKey R d) 1)
    (fun err => iprop(osPathS R d (.own qp) j ∗ osCallPerm (callKey R d) 1 ∗ ⌜err = interface.nil⌝))
    (by
      iintro %Φ Hpre HΦ
      wp_apply os.Stat.wp_proofDirSW d R j (.own qp) 1 $$ Hpre as %fi %err ⟨Hp, Hperm, Hor⟩
      iapply HΦ
      iframe Hp Hperm
      icases Hor with (⟨%fs, %sz, %h1, -⟩ | %h2)
      · ipureintro; exact h1.1
      · exact absurd ⟨hne.on, hfit⟩ h2.2)
  iintro %Φ ⟨-, Hpre⟩ HΦ
  wp_apply hEx $$ Hpre as %b ⟨%err, %hb, Hp, Hperm, %herr⟩
  simp only [herr, _root_.decide_true] at hb
  subst b
  iapply HΦ
  iframe Hp Hperm

end Perennial.EtcdGrove.restore
