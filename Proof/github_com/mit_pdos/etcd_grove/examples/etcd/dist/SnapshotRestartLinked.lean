/- Read membership from the server's existing reader record returned by
each commit. The record describes exactly the committed rest buckets,
including when the hook has taken the retired branch. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.BootImageLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.TrimSourceLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.EmptyVoterLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedNewSpecs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver
open mvcc.api backend.SnapshotPipe
open go_etcd_io.etcd.server.v3.etcdserver.api

def snapshotMembers (D : Data) : Prop :=
  (∃ old, restore.sourceMembers D old) ∧
    bktEnts (bktOf D mvcc.membersRemovedBI.name) = []

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Before the first applied entry neither bucket has a row. After it,
the single boot voter is the sole member. Both cases use the prefix from
the same reader record as the image. -/
theorem snapshotMembers_of_prefix (d : mvcc.KBReal) (D : Data) (id : w64)
    (γr : ReadNames) (k0 : Nat) (A : List EntryModel)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (Himg : restImg γr k0 A (rbData d.P D)) (Em : CoPset) (hL : ↑srvLogN ⊆ Em) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft A ⊢
      |={Em}=> ⌜snapshotMembers D⌝ := by
  iintro ⟨#Hinv, #HA⟩
  cases A with
  | nil =>
    iunfold srvRaftLogInv at Hinv
    icases Hinv with ⟨-, -, -, -, %hpre, -⟩
    imodintro
    ipureintro
    obtain ⟨hm, hr⟩ := restore.empty_of_prefix d D γr k0 hc hpre Himg
    exact ⟨⟨none, hm⟩, hr⟩
  | cons entry tail =>
    imod restore.single_of_prefix d D id γr k0 (entry :: tail) hc hv Himg (by simp) Em hL
      $$ [$Hinv $HA] with %hs
    imodintro
    ipureintro
    obtain ⟨⟨i, v, hm⟩, hr⟩ := hs
    exact ⟨⟨some i, v, hm⟩, hr⟩

/-- Read the evidence without consuming the stronger restart record. -/
theorem snapshotMembers_reader (d : mvcc.KBReal) (D : Data) (id : w64)
    (γr : ReadNames) (k0 : Nat) (ls : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (Em : CoPset) (hL : ↑srvLogN ⊆ Em) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvPrI γr k0 ls (rbData d.P D) ⊢
      |={Em}=> srvPrI γr k0 ls (rbData d.P D) ∗ ⌜snapshotMembers D⌝ := by
  iintro ⟨#Hinv, Hpr⟩
  iunfold srvPrI at Hpr
  icases Hpr with ⟨%A, #HA, Hn, %Himg⟩
  imod snapshotMembers_of_prefix d D id γr k0 A hc hv (Or.inl Himg) Em hL
    $$ [$Hinv $HA] with %hs
  imodintro
  isplitl [Hn]
  · iunfold srvPrI
    iexists A
    iframe HA Hn
    ipureintro; exact Himg
  ipureintro; exact hs

/-- Keep the original Last (including the stored index bound) intact. -/
def withMembers (Last : Data → IProp GF) (D : Data) : IProp GF :=
  iprop(Last D ∗ ⌜snapshotMembers D⌝)

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] hG [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
theorem withMembers_timeless (Last : Data → IProp GF) (ht : ∀ D, Timeless (Last D))
    (D : Data) : Timeless (withMembers Last D) := by
  unfold withMembers
  haveI := ht D
  infer_instance

omit [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- Recover membership directly from each committed reader state, even
after the backend has retired or the timer has released apply. -/
theorem withMembers_commit (d : mvcc.KBReal) (γr : ReadNames) (Pr : Data → IProp GF)
    (read : ∀ (S : Data) (Em : CoPset), ↑srvLogN ⊆ Em →
      srvRaftLogInv γr.raft ∗ Pr (rbData d.P S) ⊢ |={Em}=> Pr (rbData d.P S) ∗ ⌜snapshotMembers S⌝)
    (path : GoString) (hn : d.γB.db.ns = dbNs path)
    (W Pkh : IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    srvRaftLogInv γr.raft ∗
      cmtLastLawRLC d.γB d.P W Pkh Pr KB Hk Last ⊢
    cmtLastLawRLC d.γB d.P W Pkh Pr KB Hk (withMembers Last) := by
  have hL : (↑srvLogN : CoPset) ⊆ (⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN := by
    rw [hn]
    have h1 : (↑srvRaftN : CoPset) ## ↑(dbNs path) :=
      ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
    have h2 : (↑srvRaftN : CoPset) ## ↑cmtN :=
      ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
    intro q hq
    have hr := srvLogN_sub q hq
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
      ⟨CoPset.mem_full, fun h => h1 q ⟨hr, h⟩⟩, fun h => h2 q ⟨hr, h⟩⟩
  unfold cmtLastLawRLC withMembers
  iintro ⟨#Hlog, #Hlaw⟩ !> %Dl %Dn %S %X Hlc HK ⟨HL, -⟩ Ho Hp #Hh
  imod Hlaw $$ %Dl %Dn %S %X Hlc HK HL Ho Hp Hh with ⟨HK, HL, Ho, Hp⟩
  imod read S _ hL $$ [$Hlog $Hp] with ⟨Hp, %hs⟩
  imodintro
  iframe HK HL Ho Hp
  ipureintro; exact hs

omit [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- The two projections come from the same bbolt read. Even if a timer
has committed since the force, the returned D is the one in Last. -/
theorem withMembers_observe (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (Pk : IProp GF) (Pr : Data → IProp GF)
    (KB : Data → Data → IProp GF) (γt : GName) (Last : Data → IProp GF)
    (ht : ∀ D, Timeless (Last D)) :
    inv cmtN iprop(cmtBodyLast d.γB d.P (mvccW d.gx) Pk KB γt (withMembers Last) ∨
      (crashed ∗ token γt)) ⊢
    □ (□ mvccRegd d -∗ isBackend d.γB d.P (mvccW d.gx) Pk d.be Pr -∗
      observedBackend d restore.bootImage) := by
  iintro #Hnamed !> #Hr #HB
  unfold observedBackend
  iexists Pk, Pr, (observesImage d)
  iframe HB
  iintro !> %R !>
  unfold acceptsSnapshot
  isplitr
  · unfold obsWand
    iintro !> %vd %h %a %v %X - Hw - Hva Hdl - - Hfk
    iapply observesImage_of_commit hcommit d vd X v h a $$ [$Hr $Hw $Hva $Hdl $Hfk]
  iintro !>
  unfold readObservation
  iright
  iexists KB, γt, (withMembers Last)
  iframe Hnamed
  isplitr
  · ipureintro; exact withMembers_timeless Last ht
  unfold withMembers
  iintro !> %D %_ ⟨HL, %hs⟩
  imodintro
  iframe HL
  ipureintro
  exact ⟨hs, fun h T => ⟨h D T rfl rfl, hs⟩⟩

/-- The backend address is not available when fresh names are chosen.
The observer is usable at the actual address once the MVCC store has
registered there, with the same ghost names and bucket parameters. -/
def snapshotAtOpen (d : mvcc.KBReal) (Pk : IProp GF) (Pr : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ b : Loc, □ mvccRegd {d with be := b} -∗
    isBackend d.γB d.P (mvccW d.gx) Pk b Pr -∗
    observedBackend {d with be := b} restore.bootImage)

omit [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] in
/-- Supply the constructor's handoff directly from the normal opener
law. K holds the caller's other resources. Nothing here requires the
public lock to equal the stronger lock held by the commit hook. -/
theorem withMembers_handoff_of_reader (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (γr : ReadNames) (Pr : Data → IProp GF)
    (read : ∀ (S : Data) (Em : CoPset), ↑srvLogN ⊆ Em →
      srvRaftLogInv γr.raft ∗ Pr (rbData d.P S) ⊢ |={Em}=> Pr (rbData d.P S) ∗ ⌜snapshotMembers S⌝)
    (path : GoString) (hn : d.γB.db.ns = dbNs path)
    (Pk Pkh K : IProp GF) (Hk : Data → IProp GF) (D : Data)
    (i0 : Fs.Ino) (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt gq : GName) (ht : ∀ Dl Dn, Timeless (KB Dl Dn)) :
    let md : BMode HasLC.hasLC GF := .crash i0 KB IC Out gic gout γt gq rfl ht
    (K ∗ srvRaftLogInv γr.raft ∗ ⌜snapshotMembers D⌝) ∗
      kbIcMRH d.P (fun _ => mvccW d.gx) (fun _ => Pk) (fun _ => Pkh) md d.γB D Pr Hk ⊢
    commitHandoff d.γB d.P (mvccW d.gx) Pk Pkh Pr md Hk D iprop(K ∗ snapshotAtOpen d Pk Pr) := by
  intro md
  simp only [kbIcMRH, kbIcMR, commitHandoff, md]
  iintro ⟨⟨HK, #Hlog, %hs⟩, %Last, %hLt, HL, #Hlaw⟩
  ihave #Hlc := Hlaw $$ %(⟨path, hn⟩ : ∃ p : GoString, d.γB.db.ns = dbNs p)
  ihave #Hnew := withMembers_commit d γr Pr read path hn (mvccW d.gx) Pkh KB Hk Last
    $$ [$Hlog $Hlc]
  iexists (withMembers Last)
  isplitr
  · ipureintro; exact withMembers_timeless Last hLt
  isplitl [HL]
  · unfold withMembers
    iframe HL
    ipureintro; exact hs
  iframe Hnew
  iintro #Hnamed
  iframe HK
  unfold snapshotAtOpen
  iintro !> %b #Hr #HB
  ihave #Hobs := withMembers_observe hcommit {d with be := b} Pk Pr KB γt Last hLt $$ []
  · iExactEq Hnamed; rfl
  iapply Hobs $$ Hr []
  iExactEq HB; rfl

/-- Restart supplies a reader record with a fully initialized rest image. -/
theorem withMembers_handoff (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (id : w64) (γr : ReadNames) (k0 : Nat) (ls : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (path : GoString) (hn : d.γB.db.ns = dbNs path)
    (Pk Pkh K : IProp GF) (Hk : Data → IProp GF) (D : Data)
    (i0 : Fs.Ino) (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt gq : GName) (ht : ∀ Dl Dn, Timeless (KB Dl Dn)) :
    let md : BMode HasLC.hasLC GF := .crash i0 KB IC Out gic gout γt gq rfl ht
    let Pr := srvPrI (GF := GF) γr k0 ls
    (K ∗ srvRaftLogInv γr.raft ∗ ⌜snapshotMembers D⌝) ∗
      kbIcMRH d.P (fun _ => mvccW d.gx) (fun _ => Pk) (fun _ => Pkh) md d.γB D Pr Hk ⊢
    commitHandoff d.γB d.P (mvccW d.gx) Pk Pkh Pr md Hk D iprop(K ∗ snapshotAtOpen d Pk Pr) := by
  exact withMembers_handoff_of_reader hcommit d γr (srvPrI γr k0 ls)
    (fun S => snapshotMembers_reader d S id γr k0 ls hc hv)
    path hn Pk Pkh K Hk D i0 KB IC Out gic gout γt gq ht

end Perennial.EtcdGrove.etcd_dist.Skel
