/- A Snapshot service for one fixed backend generation. Keep the
selection share in the commit payload. The existing mirror proof rules
out the retired-hook alternative whenever this payload is present. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotLastLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.BornHkReal

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver
open mvcc.api backend.SnapshotPipe

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- No retirement case is hidden in the premise. A selected generation
lends its selection share to resolve the actual hook and receives it
back with the updated payload. This law does not support a swap. -/
theorem snapshotLast_selected (d : mvcc.KBReal) (γ : ApplyNames) (π : ApplyPhys)
    (Lk : TLink GF) (q : Qp) (TM : MetaCI → IProp GF) (W : IProp GF)
    (Pr : Data → IProp GF) (KB : Data → Data → IProp GF)
    (Hk Last : Data → IProp GF) [∀ S, Persistent (Hk S)]
    (path : GoString) (hn : d.γB.db.ns = dbNs path) :
    let Pk := batchLockInv (γ.withPh π) TM
    inv applyN (consInv (γ.withPh π) TRow.triv Lk) ∗
      cmtLastLawRLC d.γB d.P W Pk Pr KB Hk Last ⊢
    cmtLastLawRLC d.γB d.P W Pk Pr
      (fun Dl Dn => iprop(ghostVar γ.cur q π ∗ KB Dl Dn))
      (fun S => iprop(Hk S ∨ applyRetired (γ.withPh π))) Last := by
  intro Pk
  have hF : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN := by
    rw [hn]
    have hd : (↑applyN : CoPset) ## ↑(dbNs path) := by
      unfold applyN dbNs
      exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
    have hc : (↑applyN : CoPset) ## ↑cmtN := by
      unfold applyN cmtN bN
      exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun e => hd p ⟨h, e⟩⟩, fun e => hc p ⟨h, e⟩⟩
  unfold cmtLastLawRLC
  iintro ⟨#Hi, #HL⟩ !> %Dl %Dn %S %X Hlc ⟨Hcu, HK⟩ Hlast Ho HPr #Hhook
  iunfold obsInX at Ho
  icases Ho with ⟨Hw, Hb, Hrest⟩
  imod writer_selected_hook (γ.withPh π) TRow.triv Lk TM (Hk S) _ hF q
    $$ Hi Hcu Hb Hhook with ⟨Hcu, Hb, #HH⟩
  imod HL $$ %Dl %Dn %S %X Hlc HK Hlast [Hw Hb Hrest] HPr [] with ⟨HK, Hnew, Ho, HPr⟩
  · iunfold obsInX; iframe Hw Hb Hrest
  · iintro !>; iexact HH
  imodintro
  iframe Hnew Ho HPr
  isplitr [HK]
  · iexact Hcu
  iexact HK

/-- For a restarted member the lock itself already yields the floor.
This keeps the lock resource and never borrows a second copy of the
writer's membership buckets. -/
theorem snapshotLast_floor (π : ApplyPhys) (D : Data)
    (hm : metaIs D π.m0) (hi : 0 < uint.nat (metaIdx D)) :
    srvLockQ (GF := GF) π.q π.m0.1 ⊢
      srvLockQ π.q π.m0.1 ∗ srvFloorLast π.q D ∗ monoNatLbOwn π.q 1 := by
  iintro Hq
  ihave ⟨Hq, #Hlast⟩ := srvFloor_open π.q D π.m0 hm $$ Hq
  iframe Hq Hlast
  iunfold srvFloorLast at Hlast
  iapply monoNatLbOwn_le 1 hi $$ Hlast

/-- Use the live store law and the server's actual hook alternative.
The initial log certificate is for the reopened image. We need neither
an initial member-bucket premise nor positive-index proofs at each RPC. -/
theorem snapshotLast_reopen (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (hP : ciKeys d.P) (id : w64) (γr : ReadNames) (k0 : Nat)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (path : GoString) (hn : d.γB.db.ns = dbNs path)
    (γ : ApplyNames) (π : ApplyPhys) (Ir : IProp GF) (Q : w64 → IProp GF)
    (Lk : TLink GF) (q : Qp) (Pr : Data → IProp GF) (KB : Data → Data → IProp GF)
    (i0 : Fs.Ino) (γt : GName) (D : Data) (hm : metaIs D π.m0) (hi : 0 < uint.nat (metaIdx D)) :
    let TM := metaTMR γr.raft.raft.cl π d.γB d.P Ir Q
    let Pk := batchLockInv (γ.withPh π) TM
    let W := mvccW (GF := GF) d.gx
    let Hk := srvStoreHk (GF := GF) γr k0 (uint.nat π.m0.1) d.P
    let Ksel := fun Dl Dn => iprop(ghostVar γ.cur q π ∗ KB Dl Dn)
    let Hsel := fun S => iprop(Hk S ∨ applyRetired (γ.withPh π))
    srvRaftLogInv γr.raft ∗ srvHk γr k0 (uint.nat π.m0.1) d.P D ∗
      srvLockQ π.q π.m0.1 ∗ inv applyN (consInv (γ.withPh π) TRow.triv Lk) ∗
      cmtLastLawR d.γB d.P W Pk Pr KB Hk (srvFloorLast π.q) ∗
      cmtFresh d.γB d.P D ∗ (▷ (inoCur d.γB.db (1 : Qp).half.half i0 ∗
        dbCrashKeep d.γB.db i0 D D ∗ Ksel D D) ∨ ▷ (crashed ∗ token γt)) ⊢
    |={⊤ ∖ ↑(bN.@"rec")}=> srvLockQ π.q π.m0.1 ∗
      cmtInvLastR d.γB d.P W Pk Pk Pr Ksel γt Hsel ∗
      □ (□ mvccRegd d -∗ isBackend d.γB d.P W Pk d.be Pr -∗
        observedBackend d restore.oneVoterImage) := by
  intro TM Pk W Hk Ksel Hsel
  have ht : ∀ S, Timeless (srvFloorLast (GF := GF) π.q S) := fun _ => by infer_instance
  have hh : ∀ S, □ Hk S ⊢ srvHk γr k0 (uint.nat π.m0.1) d.P S := by
    intro S
    unfold Hk srvStoreHk
    iintro #⟨Hk, -⟩
    iexact Hk
  have hL : (↑srvLogN : CoPset) ⊆ ⊤ ∖ ↑(bN.@"rec") := by
    have hx : (↑srvRaftN : CoPset) ## ↑(bN.@"rec") :=
      ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun e => hx p ⟨srvLogN_sub p h, e⟩⟩
  iintro ⟨#Hlog, #Hcert, Hq, #Hi, #Hlaw, Hf, Hb⟩
  ihave ⟨Hq, #HL, #Hlb⟩ := snapshotLast_floor π D hm hi $$ Hq
  iunfold srvHk at Hcert
  imod restore.single_of_ilCert d D id γr k0 (uint.nat π.m0.1) (bkImage.metaIdxOf D) hc hv hi _ hL
    $$ [$Hlog $Hcert] with %hs
  ihave #Hlc := cmtLastLawRLC_of_cmtLastLawR d.γB d.P W Pk Pr KB Hk (srvFloorLast π.q) $$ Hlaw
  ihave #Hnew := snapshotLast_commit d id γr k0 (uint.nat π.m0.1) hc hv path hn W Pk Pr KB Hk
    (srvFloorLast π.q) hh $$ [$Hlog $Hlc]
  ihave #Hsel := snapshotLast_selected d γ π Lk q TM W Pr KB Hk (snapshotLast (srvFloorLast π.q))
    path hn $$ [$Hi $Hnew]
  imod cmtInvLastR_allocNamed d.γB d.P W Pk Pk Pr i0 Ksel γt Hsel D (snapshotLast (srvFloorLast π.q))
    (snapshotLast_timeless _ ht) $$ [Hf Hb] with ⟨Hinv, #Hnamed⟩
  · iframe Hsel Hf Hb
    unfold snapshotLast
    iframe HL
    ipureintro; exact fun _ => hs
  imodintro
  iframe Hq Hinv
  iintro !> #Hr #HB
  unfold observedBackend
  iexists Pk, Pr, (snapshotReady d)
  iframe HB
  iintro !> %R
  iapply accepts_one_voter hcommit d hP γr.raft.raft.cl γ π R Ir Q Ksel γt (srvFloorLast π.q) ht
    $$ [$Hr $Hlb $Hnamed]

end Perennial.EtcdGrove.etcd_dist.Skel
