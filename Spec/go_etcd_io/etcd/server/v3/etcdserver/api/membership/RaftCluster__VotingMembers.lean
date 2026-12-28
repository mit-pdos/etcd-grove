module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.ClusterUrls

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- The voting members in map order. The returned snapshot sorts these values by ID. -/
def membership.voters (mem : GMap w64 apply.MemberM) : List apply.MemberM :=
  (mem.domList.map (fun k => (mem !! k).getD default)).filter (fun m => !m.isLearner)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The reader can observe this exact map while holding the cluster lock. It gives back
the invariant's half and side condition before the scan. Its receipt `Q mem` can outlive
the lock, so the quorum checks can use the clones after the unlock. -/
def membership.observeMembers (c : Loc) (RM : membership.RcSide GF)
    (Q : GMap w64 apply.MemberM → IProp GF) : IProp GF :=
  iprop(∀ (lid : w64) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM) (rm : GMap w64 Bool),
    membership.memAt c (1 : Qp).half ms mem -∗ RM lid ms mem rm -∗
    |==> (membership.memAt c (1 : Qp).half ms mem ∗ RM lid ms mem rm ∗ Q mem))

/-- No resource is required when the reader only needs a snapshot. -/
theorem membership.observeMembers_read (c : Loc) (RM : membership.RcSide GF) :
    ⊢ membership.observeMembers c RM (fun _ => iprop(True)) := by
  unfold membership.observeMembers
  iintro %lid %ms %mem %rm Hmem HRM
  imodintro
  iframe

/-- The apply thread already has a half of the map. Agreement identifies the snapshot
and lets the caller retain that half. -/
theorem membership.observeMembers_owned (c : Loc) (RM : membership.RcSide GF)
    (mem : GMap w64 apply.MemberM) :
    membership.clusterMem (GF := GF) c mem ⊢
      membership.observeMembers c RM (fun m => iprop(⌜m = mem⌝ ∗ membership.clusterMem c mem)) := by
  unfold membership.observeMembers membership.clusterMem
  iintro ⟨%ms, Hown⟩ %lid %ms' %mem' %rm Hmem HRM
  icases membership.memAt_join c ms' ms mem' mem $$ [Hmem Hown] with ⟨%Hag, Hmem⟩
  · iframe
  obtain ⟨rfl, rfl⟩ := Hag
  icases membership.memAt_halve c _ _ $$ Hmem with ⟨Hmem, Hown⟩
  imodintro
  iframe Hmem HRM
  isplitr; (ipureintro; rfl)
  iexists _
  iexact Hown

/-- The voter snapshot contains one clone of each non-learner, in ascending ID order.
The bound follows from the cluster lock's map size bound. -/
abbrev membership.RaftCluster.VotingMembers.specAt
    (lock : membership.VoterLock GF := membership.isRaftClusterG) : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (Q : GMap w64 apply.MemberM → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      lock c RM ∗ membership.observeMembers c RM Q }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"VotingMembers")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ (mem : GMap w64 apply.MemberM) (l : List (Loc × apply.MemberM)), sl ↦* l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜(l.map Prod.snd).Perm (membership.voters mem) ∧ l.length ≤ 2 ^ 62 ∧
        (l.map Prod.snd).Pairwise (fun a b => uint.Z a.id ≤ uint.Z b.id)⌝ ∗
      Q mem ∗ ∃ lid : w64, membership.rcLocalIDAddr c ↦□ lid }}

/- The apply thread can identify the snapshot with its own member map. -/
abbrev membership.RaftCluster.VotingMembers.spec
    (lock : membership.VoterLock GF := membership.isRaftClusterG) : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (mem : GMap w64 apply.MemberM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      lock c RM ∗ membership.clusterMem c mem }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"VotingMembers")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ l : List (Loc × apply.MemberM), sl ↦* l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜(l.map Prod.snd).Perm (membership.voters mem) ∧ l.length ≤ 2 ^ 62 ∧
        (l.map Prod.snd).Pairwise (fun a b => uint.Z a.id ≤ uint.Z b.id)⌝ ∗
      membership.clusterMem c mem ∗ ∃ lid : w64, membership.rcLocalIDAddr c ↦□ lid }}

/- A concurrent RPC needs only the persistent cluster and logging facts. -/
abbrev membership.RaftCluster.VotingMembers.specRead
    (lock : membership.VoterLock GF := membership.isRaftClusterG) : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      lock c RM }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"VotingMembers")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ (mem : GMap w64 apply.MemberM) (l : List (Loc × apply.MemberM)), sl ↦* l.map Prod.fst ∗
      ([∗list] p ∈ l, membership.memberOwnV p.1 p.2) ∗
      ⌜(l.map Prod.snd).Perm (membership.voters mem) ∧ l.length ≤ 2 ^ 62 ∧
        (l.map Prod.snd).Pairwise (fun a b => uint.Z a.id ≤ uint.Z b.id)⌝ ∗
      ∃ lid : w64, membership.rcLocalIDAddr c ↦□ lid }}

theorem membership.RaftCluster.VotingMembers.specAt.toOwned {lock : membership.VoterLock GF}
    (h : membership.RaftCluster.VotingMembers.specAt (GF := GF) (hG := hG) lock) :
    membership.RaftCluster.VotingMembers.spec (GF := GF) (hG := hG) lock := by
  intro c RM mem
  iintro %Φ ⟨Hp, Hrc, Hcm⟩ HΦ
  iapply (h c RM (fun m => iprop(⌜m = mem⌝ ∗ membership.clusterMem c mem))) $$ [Hp Hrc Hcm]
  · iframe Hp Hrc
    iapply membership.observeMembers_owned $$ Hcm
  inext
  iintro %sl ⟨%snapshot, %l, Hsl, Hown, %Hv, ⟨%Heq, Hcm⟩, Hlid⟩
  subst snapshot
  iapply HΦ
  iexists l
  iframe Hsl Hown Hlid Hcm
  ipureintro; exact Hv

theorem membership.RaftCluster.VotingMembers.specAt.toRead {lock : membership.VoterLock GF}
    (h : membership.RaftCluster.VotingMembers.specAt (GF := GF) (hG := hG) lock) :
    membership.RaftCluster.VotingMembers.specRead (GF := GF) (hG := hG) lock := by
  intro c RM
  iintro %Φ ⟨Hp, Hrc⟩ HΦ
  iapply (h c RM (fun _ => iprop(True))) $$ [Hp Hrc]
  · iframe Hp Hrc
    iapply membership.observeMembers_read
  inext
  iintro %sl ⟨%snapshot, %l, Hsl, Hown, %Hv, -, Hlid⟩
  iapply HΦ
  iexists snapshot, l
  iframe Hsl Hown Hlid
  ipureintro; exact Hv

end spec

end EtcdGrove
end Perennial
