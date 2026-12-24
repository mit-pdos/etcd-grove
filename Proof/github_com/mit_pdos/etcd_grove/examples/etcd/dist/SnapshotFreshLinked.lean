/- A fresh server can commit an image before its initial membership has
been written. The reader record already identifies the applied prefix. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotRestartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshRtMeta
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootKB
public import Proof.go_etcd_io.etcd.server.v3.storage.GuardedStorageSpecs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend mvcc.api go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Read membership from srvPr alone. The one-shot freshRestProtect
resource stays untouched, even while the initial image is still cold. -/
theorem snapshotMembers_fresh_reader (d : mvcc.KBReal) (D : Data) (id : w64)
    (γr : ReadNames) (k0 : Nat) (ls lw g : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (Em : CoPset) (hL : ↑srvLogN ⊆ Em) :
    srvRaftLogInv (GF := GF) γr.raft ∗ freshRestPr γr k0 ls lw g (rbData d.P D) ⊢
      |={Em}=> freshRestPr γr k0 ls lw g (rbData d.P D) ∗ ⌜snapshotMembers D⌝ := by
  unfold freshRestPr srvPr
  iintro ⟨#Hinv, ⟨%A, #HA, Hn, %Himg⟩, Hprotect⟩
  imod snapshotMembers_of_prefix d D id γr k0 A hc hv Himg Em hL
    $$ [$Hinv $HA] with %hs
  imodintro
  iframe Hprotect
  isplitl [Hn]
  · iexists A
    iframe HA Hn
    ipureintro; exact Himg
  ipureintro; exact hs

/-- Keep the open caller's other resources and add a persistent observer
for the registered backend. Each later commit reuses the same reader law. -/
theorem withMembers_fresh (hcommit : mvccImage_commit.law (GF := GF))
    (gx : GName) (lim id : w64) (γr : ReadNames) (k0 : Nat) (ls lw g : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (Pk Pkh K : BNames → IProp GF) (Hk : BNames → Data → IProp GF) (D : Data)
    (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt gq : GName) (ht : ∀ Dl Dn, Timeless (KB Dl Dn)) :
    let md : BModeF HasLC.hasLC GF := .crash KB IC Out gic gout γt gq rfl ht
    let Pr := freshRestPr (GF := GF) γr k0 ls lw g
    handsOffCommit (bootP lim) (fun _ => mvccW gx) Pk Pkh
      (fun γ => iprop(K γ ∗ srvRaftLogInv γr.raft ∗ ⌜snapshotMembers D⌝))
      (fun γ => iprop(K γ ∗ snapshotAtOpen {bootKB γ null gx lim with cm := true} (Pk γ) Pr))
      md D (fun _ => Pr) Hk := by
  intro md Pr i0 γ path hn
  let d := {bootKB γ null gx lim with cm := true}
  exact withMembers_handoff_of_reader hcommit d γr Pr
    (fun S => snapshotMembers_fresh_reader d S id γr k0 ls lw g hc hv)
    path hn (Pk γ) (Pkh γ) (K γ) (Hk γ) D i0 KB IC Out gic gout γt gq ht

end Perennial.EtcdGrove.etcd_dist.Skel
