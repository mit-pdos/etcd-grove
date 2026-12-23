/- Read membership from the server's existing reader record returned by
each commit. The record describes exactly the committed rest buckets,
including when the hook has taken the retired branch. -/
module

public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.ObserveOneVoterLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewAlloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver
open mvcc.api backend.SnapshotPipe
open go_etcd_io.etcd.server.v3.etcdserver.api

def snapshotMembers (D : Data) : Prop :=
  (∃ i v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr i, v)]) ∧
    bktEnts (bktOf D mvcc.membersRemovedBI.name) = []

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Read the evidence without consuming the stronger restart record. -/
theorem snapshotMembers_reader (d : mvcc.KBReal) (D : Data) (id : w64)
    (γr : ReadNames) (k0 : Nat) (ls : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (Em : CoPset) (hL : ↑srvLogN ⊆ Em) :
    srvRaftLogInv (GF := GF) γr.raft ∗ monoNatLbOwn ls 1 ∗ srvPrI γr k0 ls (rbData d.P D) ⊢
      |={Em}=> srvPrI γr k0 ls (rbData d.P D) ∗ ⌜snapshotMembers D⌝ := by
  iintro ⟨#Hinv, #Hlb, Hpr⟩
  iunfold srvPrI at Hpr
  icases Hpr with ⟨%A, #HA, Hn, %Himg⟩
  ihave %Hlen := monoNatLbOwn_valid ls _ A.length 1 $$ Hn Hlb
  imod restore.single_of_prefix d D id γr k0 A hc hv (Or.inl Himg) Hlen.2 Em hL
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

/-- The log lower bound concerns the reader state. It never requires
that a retired backend is still selected or the timer still owns apply. -/
theorem withMembers_commit (d : mvcc.KBReal) (id : w64) (γr : ReadNames) (k0 : Nat) (ls : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (path : GoString) (hn : d.γB.db.ns = dbNs path)
    (W Pkh : IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF) :
    srvRaftLogInv γr.raft ∗ monoNatLbOwn ls 1 ∗
      cmtLastLawRLC d.γB d.P W Pkh (srvPrI γr k0 ls) KB Hk Last ⊢
    cmtLastLawRLC d.γB d.P W Pkh (srvPrI γr k0 ls) KB Hk (withMembers Last) := by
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
  iintro ⟨#Hlog, #Hlb, #Hlaw⟩ !> %Dl %Dn %S %X Hlc HK ⟨HL, -⟩ Ho Hp #Hh
  imod Hlaw $$ %Dl %Dn %S %X Hlc HK HL Ho Hp Hh with ⟨HK, HL, Ho, Hp⟩
  imod snapshotMembers_reader d S id γr k0 ls hc hv _ hL $$ [$Hlog $Hlb $Hp] with ⟨Hp, %hs⟩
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
      observedBackend d restore.oneVoterImage) := by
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

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go_etcd_io.raft.v3.Assumptions]

/-- At positive restart, borrow the reader authority before handing it
to the store. The existing payload, hook, held lock and public lock are
all unchanged. This includes the restart gate's savedLast law. -/
theorem withMembers_restart (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (id : w64) (γr : ReadNames) (k0 : Nat) (ls : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (path : GoString) (hn : d.γB.db.ns = dbNs path)
    (Pk Pkh : IProp GF) (KB : Data → Data → IProp GF) (Hk Last : Data → IProp GF)
    (ht : ∀ D, Timeless (Last D)) (i0 : Fs.Ino) (γt : GName) (D : Data)
    (j : w64) (hi : 0 < uint.nat j)
    (hp : γr.raft.pre = []) (hz : γr.raft.ai0 = W64 0)
    (ha : γr.kv.ch0 = apply.alarmChain true false false) (hl : γr.kv.log0 = [[], []]) :
    let Pr := srvPrI (GF := GF) γr k0 ls
    let W := mvccW (GF := GF) d.gx
    srvRaftLogInv γr.raft ∗ srvImageM γr.raft.raft j D ∗ kvInv γr.raft γr.kv ∗
      monoNatAuthOwn ls (1 : Qp).half (uint.nat j) ∗ Last D ∗
      cmtLastLawRLC d.γB d.P W Pkh Pr KB Hk Last ∗
      cmtFresh d.γB d.P D ∗ (▷ (inoCur d.γB.db (1 : Qp).half.half i0 ∗
        dbCrashKeep d.γB.db i0 D D ∗ KB D D) ∨ ▷ (crashed ∗ token γt)) ⊢
    |={⊤ ∖ ↑(bN.@"rec")}=> Pr (rbData d.P D) ∗ cmtInvLastR d.γB d.P W Pk Pkh Pr KB γt Hk ∗
      □ (□ mvccRegd d -∗ isBackend d.γB d.P W Pk d.be Pr -∗
        observedBackend d restore.oneVoterImage) := by
  intro Pr W
  have hL : (↑srvLogN : CoPset) ⊆ ⊤ ∖ ↑(bN.@"rec") := by
    have hx : (↑srvRaftN : CoPset) ## ↑(bN.@"rec") :=
      ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun e => hx p ⟨srvLogN_sub p h, e⟩⟩
  iintro ⟨#Hlog, #Himg, #Hkv, Hls, HL, #Hlaw, Hf, Hb⟩
  ihave #Hn := monoNatLbOwn_get ls (1 : Qp).half (uint.nat j) $$ Hls
  ihave #Hlb := monoNatLbOwn_le 1 hi $$ Hn
  ihave Hp := srvPrI_recv γr k0 d D j ls hp hz hc ha hl $$ [$Himg $Hlog $Hkv $Hls]
  imod snapshotMembers_reader d D id γr k0 ls hc hv _ hL $$ [$Hlog $Hlb $Hp] with ⟨Hp, %hs⟩
  ihave #Hnew := withMembers_commit d id γr k0 ls hc hv path hn W Pkh KB Hk Last
    $$ [$Hlog $Hlb $Hlaw]
  imod cmtInvLastR_allocNamed d.γB d.P W Pk Pkh Pr i0 KB γt Hk D (withMembers Last)
    (withMembers_timeless Last ht) $$ [HL Hf Hb] with ⟨Hinv, #Hnamed⟩
  · iframe Hnew Hf Hb
    unfold withMembers
    iframe HL
    ipureintro; exact hs
  imodintro
  iframe Hp Hinv
  iapply withMembers_observe hcommit d Pk Pr KB γt Last ht $$ Hnamed

end Perennial.EtcdGrove.etcd_dist.Skel
