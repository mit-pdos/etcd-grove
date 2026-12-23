module
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueOps

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [EM : EtcdModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

abbrev newKV.specQueue : Prop :=
  ∀ (kv : GoInterfaceOk) (pfx key val : GoString) (lease lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗ levelTok 0 ∗ (queueTxn kv pfx lease ∗ etcdReached lo ∗ ⌜pfx <+: key ∧ key.length ≤ recipesStrMax ∧ val.length ≤ recipesStrMax⌝) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.newKV))
      (Val #(GoInterface.ok kv))) (Val #key)) (Val #val)) (Val #lease))
  {{ (rk : Loc) (err : GoInterface), RET (PairV #rk #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ r : w64, ownRemoteKV rk ⟨GoInterface.ok kv, key, r, val⟩ ∗
        etcdReached r ∗ keyCreatedAt pfx key val lease r ∗
        ⌜sint.Z lo ≤ sint.Z r ∧ sint.Z r < 2 ^ 63 - 1⌝) ∨
      (concurrency.isPkgErr ErrKeyExists err ∗ ⌜rk = null⌝ ∗ ∃ r : w64, etcdReached r ∗
        etcdPresent pfx key r ∗ ⌜sint.Z lo ≤ sint.Z r⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ rk = null⌝ ∗ kvErr err)) }}

theorem newKV.wp_proofQueue (hPNK : putNewKV.specQueue (GF := GF) (hG := hG)) :
    newKV.specQueue (GF := GF) (hG := hG) := by
  intro kv pfx key val lease lo
  wp_start as ⟨Hlt, #Hkv, #Hlo, %Hk⟩
  wp_auto
  wp_apply hPNK kv pfx key val lease lo $$ [$Hlt $Hpkg $Hkv $Hlo] as %rev %err ⟨Hlt, Hres⟩
  · ipureintro; exact Hk
  icases Hres with (⟨%Heq, #Hr, #Hc, -, %Hrr⟩ | ⟨#Herr, %Hrev, %r, #Hr, #Hp, %Hlr⟩ | ⟨%Hne, #Hce⟩)
  · subst Heq
    wp_auto
    irename «$r0» => Hrk
    generalize «$r0_ptr» = rk at *
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists rev
    unfold ownRemoteKV RemoteKVSt.val'
    iframe Hrk Hr Hc
    ipureintro; exact ⟨Hk.2.1, Hrr⟩
  · ihave %Hne : ⌜err ≠ GoInterface.nil⌝ $$ [Herr]
    · unfold concurrency.isPkgErr; icases Herr with ⟨-, %H⟩; ipureintro; exact H
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright; ileft
    iframe Herr
    isplitr
    · ipureintro; rfl
    iexists r
    iframe Hr Hp
    ipureintro; exact Hlr
  · obtain ⟨Hne, -⟩ := Hne
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright; iright
    iframe Hce
    ipureintro; exact ⟨Hne, rfl⟩

end Perennial.EtcdGrove.recipes
end
