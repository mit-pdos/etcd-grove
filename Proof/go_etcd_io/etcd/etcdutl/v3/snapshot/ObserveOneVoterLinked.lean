/- Both observations are made on the same writer image. The caller
keeps all the commit inputs, including the post-bootstrap prefix. -/
module
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.SnapshotVoterLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotServiceLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open backend backend.SnapshotPipe Iris Iris.BI Iris.ProofMode mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver.api

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- A single input condition for the downloader and the offline restore. -/
def oneVoterImage (D : Data) (T : Nat) : Prop :=
  validImage D T ∧
    (∃ i v, bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr i, v)]) ∧
    bktEnts (bktOf D mvcc.membersRemovedBI.name) = []

private theorem observe_history (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (D : Data) (Pk : IProp GF) :
    (□ mvccRegd (GF := GF) d ∗ obsIn d.γB d.P (mvccW d.gx) Pk D) ⊢
      (□ mvccRegd d ∗ obsIn d.γB d.P (mvccW d.gx) Pk D) ∗ ⌜∀ T, validImage D T⌝ := by
  refine (and_intro .rfl ?_).trans persistent_and_sep_mp
  unfold obsIn
  iintro ⟨#Hr, Hw, -, ⟨%X, Hview, Hdl⟩, -, -, Hfk⟩
  ihave %h := observesImage_of_commit hcommit d _ X _ (hkData d.P D) (rbData d.P D)
    $$ [$Hr $Hw $Hview $Hdl $Hfk]
  ipureintro
  exact fun T => h D T rfl rfl

variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The two pieces of evidence must come from one commit frame. A reader
cannot substitute a later configuration for the membership of D. -/
theorem observe_one_voter (hcommit : mvccImage_commit.law (GF := GF))
    (d : mvcc.KBReal) (D : Data) (Pk : IProp GF) (id : w64)
    (γr : ReadNames) (k0 : Nat) (γls : GName)
    (hc : γr.kv.c0 = W64 0) (hv : γr.raft.raft.vs = [id])
    (Em : CoPset) (hL : ↑srvLogN ⊆ Em) :
    □ mvccRegd (GF := GF) d ∗ obsIn d.γB d.P (mvccW d.gx) Pk D ∗
      srvRaftLogInv γr.raft ∗ monoNatLbOwn γls 1 ∗ srvPr γr k0 γls (rbData d.P D) ⊢
    |={Em}=> obsIn d.γB d.P (mvccW d.gx) Pk D ∗ srvPr γr k0 γls (rbData d.P D) ∗
      ⌜∀ T, oneVoterImage D T⌝ := by
  iintro ⟨#Hr, Hi, #Hlog, #Hlb, Hp⟩
  ihave ⟨⟨-, Hi⟩, %hist⟩ := observe_history hcommit d D Pk $$ [$Hr $Hi]
  imod single_of_srvPr d D id γr k0 γls hc hv Em hL $$ [$Hlog $Hlb $Hp] with ⟨Hp, %hs⟩
  imodintro
  iframe Hi Hp
  ipureintro
  exact fun T => ⟨hist T, hs⟩

end Perennial.EtcdGrove.restore
