/-
The EPaxos* peer messages as they are on the wire (the wire layer's vocabulary): field for field as
`examples/dsverify/epaxos-star/epaxos/defs.go` declares them, integers the Go types' words (`w32` for
`int32`, `w8` for `int8` statuses), commands `WCmd` (`Interface/Wire.lean`), with the replica
framework's beacons. As `Epaxos/`'s `Model/Msg.lean`, but: `TryPreAccept`/`TryPreAcceptReply` are gone;
`Validate`, `ValidateOK`, `Waiting` are new; `PrepareReply` has `InitSeq`/`InitDeps`.

**Namespace `wmsg`** (notes/epaxos-optimized-quorum-plan.md §12.2, problem 1, and §12.7): the part's
model (`Model/State.lean`) declares the protocol's records under the same names in `model` (`Nat`/`Int`
fields, no beacons), so the wire records have a namespace of their own; etc/copy-part.py rewrites the
copies' `open … model` into `open model hiding …` and `open wmsg`. This module imports the model (and
the code's bound on `n`, `Model/Bound.lean`) so that every module of the wire layer sees both.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.Wire
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Bound

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.wmsg

deriving instance DecidableEq for WCmd
deriving instance Inhabited for WCmd

/-- `epaxos.Prepare` -/
structure Prepare where
  leaderId : w32
  replica : w32
  inst : w32
  ballot : w32
deriving DecidableEq, Inhabited

/-- `epaxos.PrepareReply` (with EPaxos*'s `InitSeq`, `InitDeps`) -/
structure PrepareReply where
  acceptorId : w32
  replica : w32
  inst : w32
  ballot : w32
  vballot : w32
  status : w8
  command : List WCmd
  seq : w32
  deps : List w32
  initSeq : w32
  initDeps : List w32
deriving DecidableEq, Inhabited

/-- `epaxos.PreAccept` -/
structure PreAccept where
  leaderId : w32
  replica : w32
  inst : w32
  ballot : w32
  command : List WCmd
  seq : w32
  deps : List w32
deriving DecidableEq, Inhabited

/-- `epaxos.PreAcceptReply` -/
structure PreAcceptReply where
  replica : w32
  inst : w32
  ballot : w32
  vballot : w32
  seq : w32
  deps : List w32
  committedDeps : List w32
  status : w8
deriving DecidableEq, Inhabited

/-- `epaxos.Accept` (with the commands, fix R-ACC) -/
structure Accept where
  leaderId : w32
  replica : w32
  inst : w32
  ballot : w32
  command : List WCmd
  seq : w32
  deps : List w32
deriving DecidableEq, Inhabited

/-- `epaxos.AcceptReply` -/
structure AcceptReply where
  replica : w32
  inst : w32
  ballot : w32
deriving DecidableEq, Inhabited

/-- `epaxos.Commit` -/
structure Commit where
  leaderId : w32
  replica : w32
  inst : w32
  ballot : w32
  command : List WCmd
  seq : w32
  deps : List w32
deriving DecidableEq, Inhabited

/-- `epaxos.Validate` (Fig. 5 l. 60: the recovering coordinator's proposal; `Accept`'s fields and
wire layout) -/
structure Validate where
  leaderId : w32
  replica : w32
  inst : w32
  ballot : w32
  command : List WCmd
  seq : w32
  deps : List w32
deriving DecidableEq, Inhabited

/-- `epaxos.ValidateOK` (Fig. 5 l. 87: the invalidating instances, three parallel slices) -/
structure ValidateOK where
  acceptorId : w32
  replica : w32
  inst : w32
  ballot : w32
  iReplica : List w32
  iInstance : List w32
  iStatus : List w32
deriving DecidableEq, Inhabited

/-- `epaxos.Waiting` (Fig. 5 l. 68) -/
structure Waiting where
  replica : w32
  inst : w32
  k : w32
deriving DecidableEq, Inhabited

/-- A message on a peer stream: the protocol messages (each preceded on the wire by its rpc code,
`epaxos.New`'s registrations in order from `defs.RPC_TABLE` = 9: Prepare 9, PrepareReply 10,
PreAccept 11, PreAcceptReply 12, Accept 13, AcceptReply 14, Commit 15, Validate 16, ValidateOK 17,
Waiting 18) and the replica framework's beacons (`GENERIC_SMR_BEACON` 6,
`GENERIC_SMR_BEACON_REPLY` 7, an int64 timestamp each). -/
inductive Msg where
  | prepare (m : Prepare)
  | prepareReply (m : PrepareReply)
  | preAccept (m : PreAccept)
  | preAcceptReply (m : PreAcceptReply)
  | accept (m : Accept)
  | acceptReply (m : AcceptReply)
  | commit (m : Commit)
  | validate (m : Validate)
  | validateOK (m : ValidateOK)
  | waiting (m : Waiting)
  | beacon (ts : w64)
  | beaconReply (ts : w64)
deriving DecidableEq, Inhabited

/-- The message's code byte on the wire. -/
def Msg.code : Msg → w8
  | .prepare _ => W8 9
  | .prepareReply _ => W8 10
  | .preAccept _ => W8 11
  | .preAcceptReply _ => W8 12
  | .accept _ => W8 13
  | .acceptReply _ => W8 14
  | .commit _ => W8 15
  | .validate _ => W8 16
  | .validateOK _ => W8 17
  | .waiting _ => W8 18
  | .beacon _ => W8 6
  | .beaconReply _ => W8 7

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.wmsg
