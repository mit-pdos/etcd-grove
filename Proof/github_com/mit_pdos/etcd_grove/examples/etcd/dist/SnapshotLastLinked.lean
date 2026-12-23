/- Preserve the one-voter record in the backend's existing Last cell.
The seed may predate the first configuration entry. Snapshot must
independently establish a positive index, including on a no-op commit. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.ObserveOneVoterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvHk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentFloor
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BeginGlue

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.server.v3.etcdserver.api

def snapshotMembers (D : Data) : Prop :=
  (∃ i v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr i, v)]) ∧
    bktEnts (bktOf D mvcc.membersRemovedBI.name) = []

variable {GF : BundledGFunctors}

def snapshotLast (Last : Data → IProp GF) (D : Data) : IProp GF :=
  iprop(Last D ∗ ⌜0 < uint.nat (metaIdx D) → snapshotMembers D⌝)

theorem snapshotLast_timeless (Last : Data → IProp GF) (ht : ∀ D, Timeless (Last D))
    (D : Data) : Timeless (snapshotLast Last D) := by
  unfold snapshotLast
  haveI := ht D
  infer_instance

theorem snapshotLast_zero (Last : Data → IProp GF) (D : Data) (hz : uint.nat (metaIdx D) = 0) :
    Last D ⊢ snapshotLast Last D := by
  iintro HL
  unfold snapshotLast
  iframe HL
  ipureintro; omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The hook supplies the certificate for exactly S. Preserve all
resources, including the original Last and the credit-consuming law. -/
theorem snapshotLast_commit (d : mvcc.KBReal) (id : w64) (γr : ReadNames) (k0 n0 : Nat)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (path : GoString) (hn : d.γB.db.ns = dbNs path)
    (W Pk : IProp GF) (Pr : Data → IProp GF) (KB : Data → Data → IProp GF)
    (Hk Last : Data → IProp GF) (hh : ∀ S, □ Hk S ⊢ srvHk γr k0 n0 d.P S) :
    srvRaftLogInv γr.raft ∗ cmtLastLawRLC d.γB d.P W Pk Pr KB Hk Last ⊢
      cmtLastLawRLC d.γB d.P W Pk Pr KB Hk (snapshotLast Last) := by
  have hL : (↑srvLogN : CoPset) ⊆ (⊤ \ ↑d.γB.db.ns) \ ↑cmtN := by
    rw [hn]
    have h1 : (↑srvRaftN : CoPset) ## ↑(dbNs path) :=
      ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
    have h2 : (↑srvRaftN : CoPset) ## ↑cmtN :=
      ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
    intro q hq
    have hr := srvLogN_sub q hq
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
      ⟨CoPset.mem_full, fun h => h1 q ⟨hr, h⟩⟩, fun h => h2 q ⟨hr, h⟩⟩
  unfold cmtLastLawRLC snapshotLast
  iintro ⟨#Hlog, #Hlaw⟩ !> %Dl %Dn %S %X Hlc HK ⟨HL, -⟩ Ho Hp #Hh
  imod Hlaw $$ %Dl %Dn %S %X Hlc HK HL Ho Hp Hh with ⟨HK, HL, Ho, Hp⟩
  by_cases h : 0 < uint.nat (metaIdx S)
  · ihave #Hcert := hh S $$ Hh
    iunfold srvHk at Hcert
    imod restore.single_of_ilCert d S id γr k0 n0 (bkImage.metaIdxOf S) hc hv h _ hL
      $$ [$Hlog $Hcert] with %hs
    imodintro
    iframe HK HL Ho Hp
    ipureintro; exact fun _ => hs
  · imodintro
    iframe HK HL Ho Hp
    ipureintro; exact fun hp => (h hp).elim

open backend.SnapshotPipe mvcc.api

/-- These are the two observations available to an ordinary Snapshot
registration. The membership fact is kept separately in the commit cell. -/
def snapshotReady (d : mvcc.KBReal) : ObsQ := fun vd h r v =>
  observesImage d vd h r v ∧ ∀ S, hkData d.P S = h → 0 < uint.nat (metaIdx S)

theorem snapshotReady_wand (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (hP : ciKeys d.P) (cl : Cluster) (γ : ApplyNames)
    (π : ApplyPhys) (R Ir : IProp GF) (Q : w64 → IProp GF) :
    □ mvccRegd d ∗ monoNatLbOwn π.q 1 ⊢
      obsWand d.γB d.P (mvccW d.gx)
        (batchLockInv (γ.withPh π) (metaTMR cl π d.γB d.P Ir Q)) R (snapshotReady d) := by
  unfold obsWand snapshotReady
  iintro ⟨#Hr, #Hlb⟩ !> %vd %h %r %v %X - Hw Hpk Hva Hdl Hh - Hfk
  ihave %hi := observesImage_of_commit hcommit d vd X v h r $$ [$Hr $Hw $Hva $Hdl $Hfk]
  iunfold batchLockInv at Hpk
  icases Hpk with ⟨%mm, -, Htm, -⟩
  rw [metaTMR_unfold]
  icases Htm with ⟨⟨%D, Hk, %hm, -⟩, -, HQ, -⟩
  iunfold hkOwn at Hh Hk
  ihave %heq := ghostVar_agree d.γB.hkd _ _ _ _ $$ Hh Hk
  iunfold srvLockQ at HQ
  ihave %hl := monoNatLbOwn_valid π.q 1 (uint.nat mm.1) 1 $$ HQ Hlb
  ipureintro
  refine ⟨hi, fun S hS => ?_⟩
  have hs := metaIs_of_hkData hP (heq.symm.trans hS.symm) hm
  rw [metaIdx_of_metaIs hs]
  exact hl.2

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] hG [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- Take membership from the cell for the very same bbolt read, without
retaining a writer or delaying a concurrent reconfiguration. -/
theorem snapshotLast_read (Last : Data → IProp GF) (D : Data) (d : mvcc.KBReal)
    (h : obsAt d.P (snapshotReady d) D) :
    snapshotLast Last D ⊢ snapshotLast Last D ∗ ⌜∀ T, restore.oneVoterImage D T⌝ := by
  refine (and_intro .rfl ?_).trans persistent_and_sep_mp
  unfold snapshotLast
  iintro ⟨-, %hm⟩
  ipureintro
  exact fun T => ⟨h.1 D T rfl rfl, hm (h.2 D rfl)⟩

/-- The authority retained at allocation suffices to strengthen the
handler's contract. A request needs only the index floor and the
registered store, even if it observes a later commit than it forced. -/
theorem accepts_one_voter (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (hP : ciKeys d.P) (cl : Cluster) (γ : ApplyNames)
    (π : ApplyPhys) (R Ir : IProp GF) (Q : w64 → IProp GF)
    (KB : Data → Data → IProp GF) (γt : GName) (Last : Data → IProp GF)
    (ht : ∀ D, Timeless (Last D)) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR cl π d.γB d.P Ir Q)
    □ mvccRegd d ∗ monoNatLbOwn π.q 1 ∗
      inv cmtN iprop(cmtBodyLast d.γB d.P (mvccW d.gx) Pk KB γt (snapshotLast Last) ∨
        (crashed ∗ token γt)) ⊢
    □ acceptsSnapshot d.γB d.P (mvccW d.gx) Pk R (snapshotReady d) restore.oneVoterImage := by
  intro Pk
  iintro ⟨#Hr, #Hlb, #Hinv⟩ !>
  unfold acceptsSnapshot
  isplitr
  · iapply snapshotReady_wand hcommit d hP cl γ π R Ir Q $$ [$Hr $Hlb]
  iintro !>
  unfold readObservation
  iright
  iexists KB, γt, (snapshotLast Last)
  iframe Hinv
  isplitr
  · ipureintro; exact snapshotLast_timeless Last ht
  iintro !> %D %h HL
  ihave ⟨HL, %hs⟩ := snapshotLast_read Last D d h $$ HL
  imodintro
  iframe HL
  ipureintro; exact fun _ => hs

/-- Seed the backend before any RPC can arrive. A fresh DB needs no
members at index zero. A recovered DB must supply its existing record.
The positive floor is demanded only when making the service available. -/
theorem snapshotLast_install (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (hP : ciKeys d.P) (id : w64) (γr : ReadNames) (k0 n0 : Nat)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (path : GoString) (hn : d.γB.db.ns = dbNs path)
    (γ : ApplyNames) (π : ApplyPhys) (Ir : IProp GF) (Q : w64 → IProp GF)
    (Pkh : IProp GF) (Pr : Data → IProp GF) (KB : Data → Data → IProp GF)
    (Hk Last : Data → IProp GF) (hh : ∀ S, □ Hk S ⊢ srvHk γr k0 n0 d.P S)
    (ht : ∀ D, Timeless (Last D)) (i0 : Fs.Ino) (γt : GName) (D : Data)
    (hseed : 0 < uint.nat (metaIdx D) → snapshotMembers D) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π d.γB d.P Ir Q)
    let W := mvccW (GF := GF) d.gx
    srvRaftLogInv γr.raft ∗ Last D ∗ cmtLastLawRLC d.γB d.P W Pkh Pr KB Hk Last ∗
      cmtFresh d.γB d.P D ∗ (▷ (inoCur d.γB.db (1 : Qp).half.half i0 ∗
        dbCrashKeep d.γB.db i0 D D ∗ KB D D) ∨ ▷ (crashed ∗ token γt)) ⊢
    |={⊤ \ ↑(bN.@"rec")}=> cmtInvLastR d.γB d.P W Pk Pkh Pr KB γt Hk ∗
      □ (□ mvccRegd d -∗ monoNatLbOwn π.q 1 -∗ isBackend d.γB d.P W Pk d.be Pr -∗
        observedBackend d restore.oneVoterImage) := by
  intro Pk W
  iintro ⟨#Hlog, HL, #Hlaw, Hf, Hb⟩
  ihave #Hnew := snapshotLast_commit d id γr k0 n0 hc hv path hn W Pkh Pr KB Hk Last hh
    $$ [$Hlog $Hlaw]
  imod cmtInvLastR_allocNamed d.γB d.P W Pk Pkh Pr i0 KB γt Hk D (snapshotLast Last)
    (snapshotLast_timeless Last ht) $$ [HL Hf Hb] with ⟨Hinv, #Hnamed⟩
  · iframe Hnew Hf Hb
    unfold snapshotLast
    iframe HL
    ipureintro; exact hseed
  imodintro
  iframe Hinv
  iintro !> #Hr #Hlb #HB
  unfold observedBackend
  iexists Pk, Pr, (snapshotReady d)
  iframe HB
  iintro !> %R
  iapply accepts_one_voter hcommit d hP γr.raft.raft.cl γ π R Ir Q KB γt Last ht
    $$ [$Hr $Hlb $Hnamed]

end Perennial.EtcdGrove.etcd_dist.Skel
