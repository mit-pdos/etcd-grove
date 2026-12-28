/- The same LeaderKey returned by Campaign goes to Proclaim and Resign.
   Keep the campaign's observation as the lower bound for Resign, even
   when the lease expired while the campaign was waiting. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.CampaignServiceLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.ResumeServiceLinked

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode concurrency v3election
open go_etcd_io.etcd.server.v3.etcdserver.api.v3election

/-- Both services append a slash and the signed lease ID in hexadecimal.
An int64 contributes at most sixteen digits and a sign. -/
theorem sessionKey_recv [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
    (name : GoString) (id : w64) (maxReq : Nat)
    (h : name.length + 18 ≤ v3rpc.etcdMaxRecvMsgSize maxReq) :
    v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
    v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) (sessionKey (name ++ go!"/") id) := by
  have := fmt.length_hexPad_zero_le (sint.Z id) (by word)
  have hslash : (go!"/").length = 1 := by decide
  unfold v3rpc.grpcRecvBytesOk sessionKey
  rw [List.length_append, List.length_append]
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [EM : EtcdModel GF]

omit [GooseSemantics] in
/-- A request using the acquired key meets the handler's byte bounds.
Keep the original acquisition evidence available for a fence check. -/
theorem acquisition_recv (name key : GoString) (id c : w64) (tx : Loc) (fresh : Bool)
    (maxReq : Nat) (h : name.length + 18 ≤ v3rpc.etcdMaxRecvMsgSize maxReq) :
    acquisition (GF := GF) (name ++ go!"/") key id c tx fresh ⊢
      ⌜name <+: key ∧ v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
        v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝ ∗
      acquisition (name ++ go!"/") key id c tx fresh := by
  unfold acquisition
  iintro ⟨%Hkey, #Htx, Hstate⟩
  iframe Htx Hstate
  ipureintro
  subst key
  refine ⟨⟨?_, sessionKey_recv name id maxReq h⟩, rfl⟩
  unfold sessionKey
  rw [List.append_assoc]
  exact List.prefix_append _ _

/-- A successful Campaign yields the actual response field and read-only
leader record consumed by both following handlers. The creation revision
is bounded by the final observation in either outcome of the wait. -/
theorem campaignReply_leader (nsl : GoSlice) (name val : GoString) (lease : w64)
    (resp : Loc) (maxReq : Nat) (h : name.length + 18 ≤ v3rpc.etcdMaxRecvMsgSize maxReq) :
    nsl ↦*□ name ∗ campaignReply (GF := GF) nsl name val lease resp GoInterface.nil ⊢
      |==> ∃ (lk : Loc) (key : GoString) (rev id R : w64),
        structFieldRef v3electionpb.CampaignResponse go!"Leader" resp ↦□ lk ∗
        leaderKeyAt lk name key rev id ∗ etcdReached R ∗
        ⌜0 < sint.Z rev ∧ sint.Z rev ≤ sint.Z R ∧ id ≠ W64 0 ∧
          (lease ≠ W64 0 → id = lease) ∧ name <+: key ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) name ∧
          v3rpc.grpcRecvBytesOk (v3rpc.etcdMaxRecvMsgSize maxReq) key⌝ := by
  unfold campaignReply
  iintro ⟨#Hname, H⟩
  icases H with (⟨-, %key, %rev, %r, %rv, %R, %id, %hdr, %lk, %ksl, %v, %lv,
    Hresp, Hlk, Hksl, %Hfields, -, #HR, -, -, ⟨%tx, %fresh, Hacq⟩, %Hrev⟩ | %He)
  rotate_left
  · exact False.elim (He.2 rfl)
  obtain ⟨-, hl, hn, hk, hr, hi, hne, hlease⟩ := Hfields
  obtain ⟨-, hpos, h₁, h₂, h₃⟩ := Hrev
  ihave ⟨%Hrecv, -⟩ := acquisition_recv name key id rev tx fresh maxReq h $$ Hacq
  iStructNamed Hresp
  ipersist Leader
  imod ownSlice_persist _ _ _ $$ Hksl with #Hkey
  iStructNamed Hlk
  ipersist Name
  ipersist Key
  ipersist Rev
  ipersist Lease
  imodintro
  iexists lk, key, rev, id, R
  isplitr
  · rw [← hl]; iexact Leader
  iframe HR
  isplitr
  · unfold leaderKeyAt
    iexists nsl, ksl
    iframe Hname Hkey
    rw [← hn, ← hk, ← hr, ← hi]
    iframe #
  ipureintro
  exact ⟨hpos, by omega, hne, hlease, Hrecv⟩

/-- Resign can return success even for an obsolete creation. In either
case the old creation is absent at an observation after the campaign. -/
theorem resignReply_retired (lk : Loc) (name key : GoString) (rev lo : w64) (resp : Loc)
    (hp : name <+: key) (hle : sint.Z rev ≤ sint.Z lo) :
    resignReply (GF := GF) lk name key rev lo resp GoInterface.nil ⊢
      ∃ R : w64, ⌜sint.Z rev ≤ sint.Z R⌝ ∗ etcdReached R ∗ notLeaderAt name key rev R := by
  unfold resignReply
  iintro (⟨-, -, %He⟩ | ⟨-, %hdr, %v, -, -, H⟩ | %He)
  · exact False.elim (He rfl)
  · icases H with (%Hout | ⟨%R, -, #HR, Hno, %Hle⟩)
    · exact absurd hp Hout
    iexists R
    iframe HR Hno
    ipureintro; omega
  exact False.elim (He.2 rfl)

end Perennial.EtcdGrove.etcd_dist_client
