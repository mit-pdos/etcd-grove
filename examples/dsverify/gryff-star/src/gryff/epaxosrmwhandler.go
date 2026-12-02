package gryff

import (
  "gryff/src/bloomfilter"
  "gryff/src/dlog"
  "encoding/binary"
  "gryff/src/epaxosproto"
  "gryff/src/fastrpc"
  "gryff/src/genericsmr"
  "gryff/src/genericsmrproto"
  "io"
  "log"
  "math"
  "gryff/src/state"
  "time"
  "gryff/src/gryffproto"
  "sync/atomic"
)

const MAX_DEPTH_DEP = 10
const DS = 5

const COMMIT_GRACE_PERIOD = 10 * 1000000000 //10 seconds (verification workaround (T2): integer constant, was 10 * 1e9)

const BF_K = 4
const BF_M_N = 32.0

// verification workaround (B2-R1): MAX_BATCH as an untyped float constant (float64(MAX_BATCH)
// converts an untyped integer constant to float64, which the pinned Perennial does not step; the
// value, 5000, is exact in float64)
const MAX_BATCH_F = 5000.0

var bf_PT uint32

const DO_CHECKPOINTING = false
const HT_INIT_SIZE = 200000
const CHECKPOINT_PERIOD = 10000

var cpMarker []state.Command
var cpcounter = 0

type Instance struct {
  Cmds           []state.Command
  ballot         int32
  Status         int8
  Seq            int32
  Deps           [DS]int32
  Base           gryffproto.ValTag
  lb             *LeaderBookkeeping
  Index, Lowlink int
  bfilter        *bloomfilter.Bloomfilter
  Slot           int32
  Leader         int32
  // fix (G16): the ballot at which the copy's current value (command, seq, deps, base) was
  // adopted (pre-accepted or accepted), as Paxos's accepted ballot; ballot is the promise
  vbal           int32
  // gryff-star: EPaxos*'s initCmd and initDep (Fig. 3 l. 14-15, Fig. 5 l. 84-85): the payload and
  // the attributes D = (seq, deps, base) of the instance's PreAccept or of the last Validate
  // received (Gryff's base is part of D: notes/epaxos-optimized-quorum-plan.md §9.2); nil initCmds
  // is the paper's bottom
  initCmds       []state.Command
  initSeq        int32
  initDeps       [DS]int32
  initBase       gryffproto.ValTag
  // gryff-star: the largest k of a Waiting(id, k) received for the instance (Fig. 5 l. 74)
  waitingK       int32
}

type instanceId struct {
  replica  int32
  instance int32
}

type LeaderBookkeeping struct {
  clientProposals   []*genericsmr.Propose
  // gryff-star: the ballot at which this replica leads the instance: 0 for its own proposal
  // (startPhase1), a recovery ballot (above every initial one) for a recovery
  // (startRecoveryForInstance)
  ballot            int32
  // gryff-star: what it leads at that ballot: PREACCEPTED (Fig. 3 l. 19-25, collecting
  // PreAccept replies), ACCEPTED (l. 34-36, collecting AcceptReplies), COMMITTED, or NONE (a
  // recovery before its Accept or Commit: preparing, validating or waiting)
  status            int8
  // every PreAccept reply so far equals the initial attributes (Fig. 3 l. 22)
  allEqual          bool
  preAcceptOKs      int
  preAcceptsSent    int
  acceptOKs         int
  // gryff-star: the attributes the leader accepts or commits: on the slow path the union of the
  // PreAccept replies (Fig. 3 l. 24: seq and deps by max, the base by its tag); in a recovery the
  // candidate D of l. 59 (with its command cmds)
  cmds              []state.Command
  seq               int32
  deps              [DS]int32
  base              gryffproto.ValTag
  // gryff-star: EPaxos*'s recovery (Fig. 5) at ballot: collecting RecoverOKs (preparing),
  // collecting ValidateOKs (validating), or waiting at l. 69 (waiting). The recovery quorum Q is
  // prepareReplies[0:qSize]; later RecoverOKs follow it (l. 76). rmax is |R_max|; inv* is the
  // set I of (potentially) invalidating instances with their reported status; validateOKs[q]:
  // q's ValidateOK is in.
  preparing         bool
  validating        bool
  waiting           bool
  prepareReplies    []*gryffproto.PrepareReply
  qSize             int
  rmax              int
  validateOKs       []bool
  nValidateOKs      int
  invReplica        []int32
  invInstance       []int32
  invStatus         []int32
  committedTime     time.Time
  executedTime      time.Time
  blockStartTime    time.Time
  numReplicasExecuted int32
  repliedClient bool
}

type ExecuteOverwrite struct {
  K state.Key
  V state.Value
  T *gryffproto.Tag
  Leader int32
  Slot int32
}

type EPaxosRMWHandler struct {
  R *Replica
  prepareChan           chan fastrpc.Serializable
  preAcceptChan         chan fastrpc.Serializable
  acceptChan            chan fastrpc.Serializable
  commitChan            chan fastrpc.Serializable
  commitShortChan       chan fastrpc.Serializable
  prepareReplyChan      chan fastrpc.Serializable
  preAcceptReplyChan    chan fastrpc.Serializable
  acceptReplyChan       chan fastrpc.Serializable
  validateChan          chan fastrpc.Serializable
  validateOKChan        chan fastrpc.Serializable
  waitingChan           chan fastrpc.Serializable
  executedChan chan fastrpc.Serializable
  prepareRPC            uint8
  prepareReplyRPC       uint8
  preAcceptRPC          uint8
  preAcceptReplyRPC     uint8
  acceptRPC             uint8
  acceptReplyRPC        uint8
  commitRPC             uint8
  commitShortRPC        uint8
  validateRPC           uint8
  validateOKRPC         uint8
  waitingRPC            uint8
  executedRPC  uint8
  InstanceSpace         [][]*Instance // the space of all instances (used and not yet used)
  crtInstance           []int32       // highest active instance numbers that this replica knows about
  CommittedUpTo         [DS]int32     // highest committed instance per replica that this replica knows about
  ExecedUpTo            []int32       // instance up to which all commands have been executed (including iteslf)
  exec                  *Exec
  conflicts1            []map[state.Key]map[state.Operation]int32
  maxSeqPerKey1         map[state.Key]map[state.Operation]int32
  conflicts             []map[state.Key]int32
  maxSeqPerKey          map[state.Key]int32
  maxSeq                int32
  latestCPEPaxosRMWHandler       int32
  latestCPInstance      int32
  instancesToRecover    chan *instanceId
  noConflicts bool
  PrevValTag            map[state.Key]gryffproto.ValTag
  executeOverwriteChan chan *ExecuteOverwrite
  // gryff-star: not implemented (the non-leaders' commit by counting PreAcceptOK and AcceptOK
  // broadcasts, which the deployment never enabled): the flag is kept and ignored
  broadcastOptimizationEnabled bool
  // EPaxos*'s f (quorums of n - f) and e (fast quorums of n - e) (Ryabinin, Gotsman, Sutra,
  // OPODIS'25, arXiv 2511.02743, Sec. 2 and 4): configureQuorums
  quorumF int
  fastE   int
  // gryff-star: the recoveries this replica leads that wait for their potentially invalidating
  // instances (Fig. 5 l. 69)
  waitingRecoveries []*instanceId
}

func NewEPaxosRMWHandler(r *Replica, noConflicts bool, broadcastOptimizationEnabled bool) *EPaxosRMWHandler {
  e := &EPaxosRMWHandler{
    R:                    r,
    prepareChan:          make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    preAcceptChan:        make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    acceptChan:           make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    commitChan:           make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    commitShortChan:      make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    prepareReplyChan:     make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    preAcceptReplyChan:   make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE*3),
    acceptReplyChan:      make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE*2),
    validateChan:         make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    validateOKChan:       make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    waitingChan:          make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    executedChan:         make(chan fastrpc.Serializable, genericsmr.CHAN_BUFFER_SIZE),
    InstanceSpace:        make([][]*Instance, r.N),
    crtInstance:          make([]int32, r.N),
    CommittedUpTo:        [DS]int32{-1, -1, -1, -1, -1},
    ExecedUpTo:           make([]int32, r.N),
    conflicts1:           make([]map[state.Key]map[state.Operation]int32, r.N),
    maxSeqPerKey1:        make(map[state.Key]map[state.Operation]int32),
    conflicts:            make([]map[state.Key]int32, r.N),
    maxSeqPerKey:         make(map[state.Key]int32),
    latestCPInstance:     -1,
    instancesToRecover:   make(chan *instanceId, genericsmr.CHAN_BUFFER_SIZE),
    noConflicts:          noConflicts,
    PrevValTag:           make(map[state.Key]gryffproto.ValTag),
    executeOverwriteChan: make(chan *ExecuteOverwrite, genericsmr.CHAN_BUFFER_SIZE),
    broadcastOptimizationEnabled: broadcastOptimizationEnabled,
  }
  e.configureQuorums()

  for i := 0; i < e.R.N; i++ {
    e.InstanceSpace[i] = make([]*Instance, 2*1024*1024)
    e.crtInstance[i] = 0
    e.ExecedUpTo[i] = -1
    e.conflicts1[i] = make(map[state.Key]map[state.Operation]int32,
      HT_INIT_SIZE)
    e.conflicts[i] = make(map[state.Key]int32, HT_INIT_SIZE)
  }

  for bf_PT = 1; math.Pow(2, float64(bf_PT))/MAX_BATCH_F < BF_M_N; {
    bf_PT++
  }

  e.exec = &Exec{e}

  cpMarker = make([]state.Command, 0)

  //register RPCs
  e.prepareRPC = e.R.RegisterRPC(new(epaxosproto.Prepare), e.prepareChan)
  e.prepareReplyRPC = e.R.RegisterRPC(new(gryffproto.PrepareReply), e.prepareReplyChan)
  e.preAcceptRPC = e.R.RegisterRPC(new(gryffproto.PreAccept), e.preAcceptChan)
  e.preAcceptReplyRPC = e.R.RegisterRPC(new(gryffproto.PreAcceptReply), e.preAcceptReplyChan)
  e.acceptRPC = e.R.RegisterRPC(new(gryffproto.EAccept), e.acceptChan)
  e.acceptReplyRPC = e.R.RegisterRPC(new(epaxosproto.AcceptReply), e.acceptReplyChan)
  e.commitRPC = e.R.RegisterRPC(new(gryffproto.ECommit), e.commitChan)
  e.commitShortRPC = e.R.RegisterRPC(new(epaxosproto.CommitShort), e.commitShortChan)
  e.validateRPC = e.R.RegisterRPC(new(gryffproto.Validate), e.validateChan)
  e.validateOKRPC = e.R.RegisterRPC(new(gryffproto.ValidateOK), e.validateOKChan)
  e.waitingRPC = e.R.RegisterRPC(new(gryffproto.Waiting), e.waitingChan)
  e.executedRPC = e.R.RegisterRPC(new(gryffproto.Executed), e.executedChan)

  dlog.Printf("PrepareRPC: %d\n", e.prepareRPC)
  dlog.Printf("PrepareReplyRPC: %d\n", e.prepareReplyRPC)
  dlog.Printf("PreAcceptRPC: %d\n", e.preAcceptRPC)
  dlog.Printf("PreAcceptReplyRPC: %d\n", e.preAcceptReplyRPC)
  dlog.Printf("AcceptRPC: %d\n", e.acceptRPC)
  dlog.Printf("AcceptReplyRPC: %d\n", e.acceptReplyRPC)
  dlog.Printf("CommitRPC: %d\n", e.commitRPC)
  dlog.Printf("CommitShortRPC: %d\n", e.commitShortRPC)
  dlog.Printf("ValidateRPC: %d\n", e.validateRPC)
  dlog.Printf("ValidateOKRPC: %d\n", e.validateOKRPC)
  dlog.Printf("WaitingRPC: %d\n", e.waitingRPC)
  dlog.Printf("ExecutedRPC: %d\n", e.executedRPC)
  // verification workaround (B-R7): the executor goroutine is started by NewReplica once the
  // replica holds this handler (it reads only fields set before; a later start is one of the
  // schedules the earlier one allowed)

  return e
}

//append a log entry to stable storage
func (e *EPaxosRMWHandler) recordInstanceMetadata(inst *Instance) {
  if !e.R.Durable {
    return
  }

  var b [9 + DS*4]byte
  binary.LittleEndian.PutUint32(b[0:4], uint32(inst.ballot))
  b[4] = byte(inst.Status)
  binary.LittleEndian.PutUint32(b[5:9], uint32(inst.Seq))
  l := 9
  for _, dep := range inst.Deps {
    binary.LittleEndian.PutUint32(b[l:l+4], uint32(dep))
    l += 4
  }
  e.R.StableStore.Write(b[:])
}

//write a sequence of commands to stable storage
func (e *EPaxosRMWHandler) recordCommands(cmds []state.Command) {
  if !e.R.Durable {
    return
  }

  if cmds == nil {
    return
  }
  for i := 0; i < len(cmds); i++ {
    cmds[i].Marshal(io.Writer(e.R.StableStore))
  }
}

//sync with the stable store
func (e *EPaxosRMWHandler) sync() {
  if !e.R.Durable {
    return
  }

  e.R.StableStore.Sync()
}

var conflicted, weird, slow, happy int
func (e *EPaxosRMWHandler) Loop(slowClockChan chan bool) {
  select {
    case <-slowClockChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      if e.R.Beacon {
        for q := int32(0); q < int32(e.R.N); q++ {
          if q == e.R.Id {
            continue
          }
          e.R.SendBeacon(q)
        }
      }
      e.R.mtx.Unlock()
      break
    case beacon := <-e.R.BeaconChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      dlog.Printf("Received Beacon from replica %d with timestamp %d\n",
          beacon.Rid, beacon.Timestamp)
      e.R.ReplyBeacon(beacon)
      e.R.mtx.Unlock()
      break
    case <-e.R.DoneAdaptingChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      for i := 0; i < e.R.N - 1; i++ { 
        e.R.myPreferredPeerOrder[i + 1] = e.R.PreferredPeerOrder[i]
      }
      e.R.mtx.Unlock()
      break
    case readS := <-e.R.readChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      read := readS.Obj.(*gryffproto.Read)
      // got Read message
      e.R.handleRead(read)
      e.R.mtx.Unlock()
      break
    case writeS := <-e.R.writeChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      write := writeS.Obj.(*gryffproto.Write)
      // got Write message
      e.R.handleWrite(write)
      e.R.mtx.Unlock()
      break
    case rmwS := <-e.R.rmwChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      rmw := rmwS.Obj.(*gryffproto.RMW)
      e.HandleRMW(rmw)
      e.R.mtx.Unlock()
      break
    case write1ProxiedS := <-e.R.write1ChanProxied:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      write1Proxied := write1ProxiedS.(*gryffproto.Write1Proxied)
      //got a Write  message
      e.R.handleWrite1Proxied(write1Proxied)
      e.R.mtx.Unlock()
      break
    case write2ProxiedS := <-e.R.write2ChanProxied:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      write2Proxied := write2ProxiedS.(*gryffproto.Write2Proxied)
      //got a Write  message
      e.R.handleWrite2Proxied(write2Proxied)
      e.R.mtx.Unlock()
      break
    case read1ProxiedS := <-e.R.read1ChanProxied:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      read1Proxied := read1ProxiedS.(*gryffproto.Read1Proxied)
      //got a Read  message
      e.R.handleRead1Proxied(read1Proxied)
      e.R.mtx.Unlock()
      break
    case read2ProxiedS := <-e.R.read2ChanProxied:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      read2Proxied := read2ProxiedS.(*gryffproto.Read2Proxied)
      //got a Read  message
      e.R.handleRead2Proxied(read2Proxied)
      e.R.mtx.Unlock()
      break
    case write1ReplyS := <-e.R.write1ReplyChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      write1Reply := write1ReplyS.(*gryffproto.Write1Reply)
      //got a Write  message
      e.R.handleWrite1Reply(write1Reply)
      e.R.mtx.Unlock()
      break
    case write1ReplyS := <-e.R.write1TimeoutChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      write1Reply := write1ReplyS.(*gryffproto.Write1Reply)
      // got a Write1 timeout message
      e.R.handleWrite1Timeout(write1Reply)
      e.R.mtx.Unlock()
      break
    case write2S := <-e.R.write2ConcurrentTimeoutChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      write2 := write2S.(*gryffproto.Write2Proxied)
      // got a concurrent Write2 timeout message
      e.R.handleWrite2ConcurrentTimeout(write2)
      e.R.mtx.Unlock()
      break
    case write2ReplyS := <-e.R.write2ReplyChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      write2Reply := write2ReplyS.(*gryffproto.Write2Reply)
      //got a Write  message
      e.R.handleWrite2Reply(write2Reply)
      e.R.mtx.Unlock()
      break
    case read1ReplyS := <-e.R.read1ReplyChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      read1Reply := read1ReplyS.(*gryffproto.Read1Reply)
      //got a Read  message
      e.R.handleRead1Reply(read1Reply)
      e.R.mtx.Unlock()
      break
    case read2ReplyS := <-e.R.read2ReplyChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      read2Reply := read2ReplyS.(*gryffproto.Read2Reply)
      //got a Read  message
      e.R.handleRead2Reply(read2Reply)
      e.R.mtx.Unlock()
      break
    case <-e.R.forceWriteChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      e.R.handleForceWrite()
      e.R.mtx.Unlock()
      break
    case prepareS := <-e.prepareChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      prepare := prepareS.(*epaxosproto.Prepare)
      //got a Prepare message
      dlog.Printf("Received Prepare for instance %d.%d\n", prepare.Replica, prepare.Instance)
      e.handlePrepare(prepare)
      e.R.mtx.Unlock()
      break
    case preAcceptS := <-e.preAcceptChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      preAccept := preAcceptS.(*gryffproto.PreAccept)
      //got a PreAccept message
      dlog.Printf("Received PreAccept for instance %d.%d\n", preAccept.LeaderId, preAccept.Instance)
      e.handlePreAccept(preAccept)
      e.R.mtx.Unlock()
      break
    case acceptS := <-e.acceptChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      accept := acceptS.(*gryffproto.EAccept)
      //got an Accept message
      dlog.Printf("Received Accept for instance %d.%d\n", accept.LeaderId, accept.Instance)
      e.handleAccept(accept)
      e.R.mtx.Unlock()
      break
    case commitS := <-e.commitChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      commit := commitS.(*gryffproto.ECommit)
      //got a Commit message
      dlog.Printf("Received Commit for instance %d.%d\n", commit.LeaderId, commit.Instance)
      e.handleCommit(commit)
      e.R.mtx.Unlock()
      break
    case commitS := <-e.commitShortChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      commit := commitS.(*epaxosproto.CommitShort)
      //got a Commit message
      dlog.Printf("Received Commit for instance %d.%d\n", commit.LeaderId, commit.Instance)
      e.handleCommitShort(commit)
      e.R.mtx.Unlock()
      break
    case prepareReplyS := <-e.prepareReplyChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      prepareReply := prepareReplyS.(*gryffproto.PrepareReply)
      //got a Prepare reply
      dlog.Printf("Received PrepareReply for instance %d.%d\n", prepareReply.Replica, prepareReply.Instance)
      e.handlePrepareReply(prepareReply)
      e.R.mtx.Unlock()
      break
    case preAcceptReplyS := <-e.preAcceptReplyChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      preAcceptReply := preAcceptReplyS.(*gryffproto.PreAcceptReply)
      //got a PreAccept reply
      dlog.Printf("Received PreAcceptReply for instance %d.%d\n", preAcceptReply.Replica, preAcceptReply.Instance)
      e.handlePreAcceptReply(preAcceptReply)
      e.R.mtx.Unlock()
      break
    case acceptReplyS := <-e.acceptReplyChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      acceptReply := acceptReplyS.(*epaxosproto.AcceptReply)
      //got an Accept reply
      dlog.Printf("Received AcceptReply for instance %d.%d\n", acceptReply.Replica, acceptReply.Instance)
      e.handleAcceptReply(acceptReply)
      e.R.mtx.Unlock()
      break
    case validateS := <-e.validateChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      validate := validateS.(*gryffproto.Validate)
      dlog.Printf("Received Validate for instance %d.%d\n", validate.Replica, validate.Instance)
      e.handleValidate(validate)
      e.R.mtx.Unlock()
      break
    case validateOKS := <-e.validateOKChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      validateOK := validateOKS.(*gryffproto.ValidateOK)
      dlog.Printf("Received ValidateOK for instance %d.%d\n", validateOK.Replica, validateOK.Instance)
      e.handleValidateOK(validateOK)
      e.R.mtx.Unlock()
      break
    case waitingS := <-e.waitingChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      waiting := waitingS.(*gryffproto.Waiting)
      dlog.Printf("Received Waiting for instance %d.%d\n", waiting.Replica, waiting.Instance)
      e.handleWaiting(waiting)
      e.R.mtx.Unlock()
      break
    case executedS := <-e.executedChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      executed := executedS.(*gryffproto.Executed)
      dlog.Printf("Received Executed for instance %d.%d\n", executed.Replica,
          executed.Instance)
      e.handleExecuted(executed)
      e.R.mtx.Unlock()
      break
    case executeOverwrite := <-e.executeOverwriteChan:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      e.executeOverwrite(executeOverwrite)
      e.R.mtx.Unlock()
      break
    case <-e.R.OnClientConnect:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      log.Printf("weird %d; conflicted %d; slow %d; happy %d\n", weird, conflicted, slow, happy)
      weird, conflicted, slow, happy = 0, 0, 0, 0
      e.R.mtx.Unlock()
      break
    case iid := <-e.instancesToRecover:
      e.R.mtx.Lock() // fix (G2): the run loop handles each message under the replica's lock
      e.startRecoveryForInstance(iid.replica, iid.instance)
      e.R.mtx.Unlock()
      break
  }
}

func (e *EPaxosRMWHandler) HandleRMW(rmw *gryffproto.RMW) {
  dlog.Printf("Handling RMW %d.%d.\n", rmw.ClientId, rmw.RequestId)
  propose := &genericsmr.Propose{
    &genericsmrproto.Propose{
      rmw.RequestId,
      state.Command{
        state.CAS,
        rmw.K,
        rmw.NewValue,
        rmw.OldValue,
      },
      0,
    },
    e.R.GetClientWriter(rmw.ClientId),
  }
  e.handlePropose(propose)
}

/***********************************
   Command execution thread        *
************************************/

func (e *EPaxosRMWHandler) executeCommands() {
  const SLEEP_TIME_NS = 1000000 // verification workaround (T2): integer constant, was 1e6
  problemInstance := make([]int32, e.R.N)
  timeout := make([]uint64, e.R.N)
  for q := 0; q < e.R.N; q++ {
    problemInstance[q] = -1
    timeout[q] = 0
  }

  for !e.R.Shutdown {
    // fix (G2): the executor runs under the replica's lock (the run loop's handlers create and
    // update the instances it reads and writes); it releases it while it sleeps
    e.R.mtx.Lock()
    executed := false
    for q := 0; q < e.R.N; q++ {
      inst := int32(0)
      for inst = e.ExecedUpTo[q] + 1; inst < e.crtInstance[q]; inst++ {
        if e.InstanceSpace[q][inst] != nil && e.InstanceSpace[q][inst].Status == epaxosproto.EXECUTED {
          dlog.Printf("[%d.%d] Already execed via dependent instance (ExecedUpTo=%d).\n", q, inst, e.ExecedUpTo[q])
          if inst == e.ExecedUpTo[q]+1 {
            e.ExecedUpTo[q] = inst
          }
          continue
        }
        if e.InstanceSpace[q][inst] == nil || e.InstanceSpace[q][inst].Status != epaxosproto.COMMITTED {
          if inst == problemInstance[q] {
            timeout[q] += SLEEP_TIME_NS
            if timeout[q] >= COMMIT_GRACE_PERIOD {
              dlog.Printf("crtInstance=%d,ExecutedUpTo=%d,problemInstance=%d,timeout=%d,q=%d,inst=%d,instspace=%+v.\n",
                e.crtInstance[q], e.ExecedUpTo[q], problemInstance[q], timeout[q], q, inst, e.InstanceSpace[q][inst])
              e.instancesToRecover <- &instanceId{int32(q), inst}
              timeout[q] = 0
            }
          } else {
            problemInstance[q] = inst
            timeout[q] = 0
          }
          if e.InstanceSpace[q][inst] == nil {
            continue
          }
          break
        }
        if e.InstanceSpace[q][inst].lb != nil {
          dlog.Printf("[%d.%d] Trying to execute at time %d.\n", q, inst, time.Now().Sub(e.InstanceSpace[q][inst].lb.committedTime))
        }
        if ok := e.exec.executeCommand(int32(q), inst); ok {
          executed = true
          if inst == e.ExecedUpTo[q]+1 {
            e.ExecedUpTo[q] = inst
          }
        }
      }
    }
    e.R.mtx.Unlock()
    if !executed {
      time.Sleep(SLEEP_TIME_NS)
    }
    //dlog.Printf("ExecedUpTo=%v, crtInstance=%v.\n", e.ExecedUpTo, e.crtInstance)
  }
}

/* Ballot helper functions */

func (e *EPaxosRMWHandler) makeUniqueBallot(ballot int32) int32 {
  return (ballot << 4) | e.R.Id
}

func (e *EPaxosRMWHandler) makeBallotLargerThan(ballot int32) int32 {
  return e.makeUniqueBallot((ballot >> 4) + 1)
}

func isInitialBallot(ballot int32) bool {
  return (ballot >> 4) == 0
}

func replicaIdFromBallot(ballot int32) int32 {
  return ballot & 15
}

/**********************************************************************
                    inter-replica communication
***********************************************************************/

func (e *EPaxosRMWHandler) replyPrepare(replicaId int32, reply *gryffproto.PrepareReply) {
  e.R.SendMsg(replicaId, e.prepareReplyRPC, reply)
}

func (e *EPaxosRMWHandler) replyPreAccept(replicaId int32, reply *gryffproto.PreAcceptReply) {
  e.R.SendMsg(replicaId, e.preAcceptReplyRPC, reply)
}

func (e *EPaxosRMWHandler) replyAccept(replicaId int32, reply *epaxosproto.AcceptReply) {
  e.R.SendMsg(replicaId, e.acceptReplyRPC, reply)
}

func (e *EPaxosRMWHandler) replyExecuted(replicaId int32,
    reply *gryffproto.Executed) {
  e.R.SendMsg(replicaId, e.executedRPC, reply)
}

func (e *EPaxosRMWHandler) bcastPrepare(replica int32, instance int32, ballot int32) {
  defer func() {
    if err := recover(); err != nil {
      dlog.Println("Prepare bcast failed:", err)
    }
  }()
  args := &epaxosproto.Prepare{e.R.Id, replica, instance, ballot}

  // gryff-star: Recover(b, id) goes to every peer (Fig. 5 l. 45), thrifty or not: a recovery
  // must hear from n - f replicas, and a thrifty Prepare to the next N/2 peers waits forever for
  // a crashed one (genericsmr never clears Alive: issues/gryff-epaxos-thrifty-two-crashes-stall)
  for q := int32(0); q < int32(e.R.N); q++ {
    if q == e.R.Id {
      continue
    }
    if !e.R.Alive[q] {
      continue
    }
    e.R.SendMsg(q, e.prepareRPC, args)
  }
}

var pa gryffproto.PreAccept

func (e *EPaxosRMWHandler) bcastPreAccept(replica int32, instance int32, ballot int32, cmds []state.Command, seq int32, deps [DS]int32, base gryffproto.ValTag) {
  defer func() {
    if err := recover(); err != nil {
      dlog.Println("PreAccept bcast failed:", err)
    }
  }()
  pa.LeaderId = e.R.Id
  pa.Replica = replica
  pa.Instance = instance
  pa.Ballot = ballot
  pa.Command = cmds
  pa.Seq = seq
  pa.Deps = deps
  pa.Base = base // fix (G20): the PreAccept carries the proposer's base (handlePreAccept compares with it)
  args := &pa

  // gryff-star: thrifty, the fast quorum's other members (n - e - 1), else every peer; a peer not
  // sent to is, to the protocol, a lost message
  n := e.R.N - 1
  if e.R.Thrifty {
    n = e.fastPathQuorum() - 1
  }

  lb := e.InstanceSpace[replica][instance].lb
  sent := 0
  for q := 0; q < e.R.N-1; q++ {
    if sent >= n {
      break
    }
    if !e.R.Alive[e.R.PreferredPeerOrder[q]] {
      continue
    }
    dlog.Printf("[%d.%d] Sending PreAccept to %d (%s).\n", replica, instance, e.R.PreferredPeerOrder[q], e.R.PeerAddrList[e.R.PreferredPeerOrder[q]])
    e.R.SendMsg(e.R.PreferredPeerOrder[q], e.preAcceptRPC, args)
    sent++
  }
  lb.preAcceptsSent = sent
}

var ea gryffproto.EAccept

func (e *EPaxosRMWHandler) bcastAccept(replica int32, instance int32, ballot int32, cmds []state.Command, seq int32, deps [DS]int32, base gryffproto.ValTag) {
  defer func() {
    if err := recover(); err != nil {
      dlog.Println("Accept bcast failed:", err)
    }
  }()

  ea.LeaderId = e.R.Id
  ea.Replica = replica
  ea.Instance = instance
  ea.Ballot = ballot
  ea.Count = int32(len(cmds))
  ea.Command = cmds // fix (G19): the Accept carries the command (handleAccept stores it)
  ea.Seq = seq
  ea.Deps = deps
  ea.Base = base // fix (G3): the Accept carries the instance's base (handleAccept stores it)
  args := &ea

  // gryff-star: thrifty, the initial leader's Accept goes to a quorum's other members (n - f - 1);
  // a recovery's goes to every peer (as its Prepare)
  n := e.R.N - 1
  if e.R.Thrifty && isInitialBallot(ballot) {
    n = e.slowQuorum() - 1
  }

  sent := 0
  for q := 0; q < e.R.N-1; q++ {
    if sent >= n {
      break
    }
    if !e.R.Alive[e.R.PreferredPeerOrder[q]] {
      continue
    }
    e.R.SendMsg(e.R.PreferredPeerOrder[q], e.acceptRPC, args)
    sent++
  }
}

var ec gryffproto.ECommit
var ecs epaxosproto.CommitShort

func (e *EPaxosRMWHandler) bcastCommit(replica int32, instance int32, cmds []state.Command, seq int32, deps [DS]int32, base gryffproto.ValTag) {
  defer func() {
    if err := recover(); err != nil {
      dlog.Println("Commit bcast failed:", err)
    }
  }()
  ec.LeaderId = e.R.Id
  ec.Replica = replica
  ec.Instance = instance
  ec.Command = cmds
  ec.Seq = seq
  ec.Deps = deps
  ec.Base = base
  args := &ec
  ecs.LeaderId = e.R.Id
  ecs.Replica = replica
  ecs.Instance = instance
  ecs.Count = int32(len(cmds))
  ecs.Seq = seq
  ecs.Deps = deps
  argsShort := &ecs

  sent := 0
  for q := 0; q < e.R.N-1; q++ {
    if !e.R.Alive[e.R.PreferredPeerOrder[q]] {
      continue
    }
    if e.R.Exec || e.R.Thrifty && sent >= e.R.N/2 {
      dlog.Printf("[%d.%d] Sending Commit to %d (%s).\n", replica, instance, e.R.PreferredPeerOrder[q], e.R.PeerAddrList[e.R.PreferredPeerOrder[q]])
      e.R.SendMsg(e.R.PreferredPeerOrder[q], e.commitRPC, args)
    } else {
      dlog.Printf("[%d.%d] Sending CommitShort to %d (%s).\n", replica, instance, e.R.PreferredPeerOrder[q], e.R.PeerAddrList[e.R.PreferredPeerOrder[q]])
      e.R.SendMsg(e.R.PreferredPeerOrder[q], e.commitShortRPC, argsShort)
      sent++
    }  
  }
}

// configureQuorums sets f, the failures tolerated (floor((n-1)/2): quorums of n - f, a majority),
// and e, the fast quorum's failures (the fast quorum is n - e). e is EPaxos*'s optimum,
// min(f, floor((n-f+1)/2)) (Ryabinin, Gotsman, Sutra, OPODIS'25, arXiv 2511.02743, Theorem 14:
// for n = 2f+1, the original EPaxos's optimized fast quorum f + floor((f+1)/2)), lowered until
// Gryff's base condition holds, (n - f - e + 1) + (floor(n/2) + 1) > n: the leader and the
// n - f - e replicas a recovery validates (l. 57's R, whose stores were at most the base after the
// RMW's invocation) meet every majority a Gryff write completes at, so a recovered base is at
// least every write completed before the invocation (notes/epaxos-optimized-quorum-plan.md §9.2;
// §9.3: at n = 5 the optimum, e = 2, makes some fast commits unrecoverable). Thrifty or not: n = 2,
// e = 0; n = 3, e = 1; n = 4, e = 1; n = 5, e = 1 (fast quorums 2, 2, 3, 4).
func (e *EPaxosRMWHandler) configureQuorums() {
  n := e.R.N
  f := (n - 1) / 2
  fe := (n - f + 1) / 2
  if fe > f {
    fe = f
  }
  for fe > 0 && (n - f - fe + 1) + (n / 2 + 1) <= n {
    fe--
  }
  e.quorumF = f
  e.fastE = fe
}

// fastPathQuorum is the fast quorum's size, n - e, the leader included.
func (e *EPaxosRMWHandler) fastPathQuorum() int {
  return e.R.N - e.fastE
}

// slowQuorum is EPaxos*'s quorum size n - f, the leader included: PreAccept replies before the
// slow path, AcceptReplies, RecoverOKs (Fig. 3 l. 20 and 35, Fig. 5 l. 51).
func (e *EPaxosRMWHandler) slowQuorum() int {
  return e.R.N - e.quorumF
}



/******************************************************************
               Helper functions
*******************************************************************/

func (e *EPaxosRMWHandler) clearHashtables() {
  for q := 0; q < e.R.N; q++ {
    e.conflicts1[q] = make(map[state.Key]map[state.Operation]int32, HT_INIT_SIZE)
    e.conflicts[q] = make(map[state.Key]int32, HT_INIT_SIZE)
  }
}

func (e *EPaxosRMWHandler) updateCommitted(replica int32) {
  for e.InstanceSpace[replica][e.CommittedUpTo[replica]+1] != nil &&
    (e.InstanceSpace[replica][e.CommittedUpTo[replica]+1].Status == epaxosproto.COMMITTED ||
      e.InstanceSpace[replica][e.CommittedUpTo[replica]+1].Status == epaxosproto.EXECUTED) {
    e.CommittedUpTo[replica] = e.CommittedUpTo[replica] + 1
    dlog.Printf("Committed up to %d.%d.\n", replica, e.CommittedUpTo[replica])
  }
}

func (e *EPaxosRMWHandler) updateConflicts(cmds []state.Command, replica int32, instance int32, seq int32) {
  if !e.noConflicts {
    for i := 0; i < len(cmds); i++ {
      opMapDep, ok := e.conflicts1[replica][cmds[i].K]
      if !ok {
        opMapDep = make(map[state.Operation]int32)
      }
      opMapSeq, ok := e.maxSeqPerKey1[cmds[i].K]
      if !ok {
        opMapSeq = make(map[state.Operation]int32)
      }

      allOpTypes := state.AllOpTypes()
      for j := 0; j < len(allOpTypes); j++ {
        if state.OpTypesConflict(cmds[i].Op, allOpTypes[j]) {
          highestInterf, ok := opMapDep[allOpTypes[j]]
          if !ok || highestInterf < instance {
            opMapDep[allOpTypes[j]] = instance
          }
          maxSeq, ok := opMapSeq[allOpTypes[j]]
          if !ok || maxSeq < seq {
            opMapSeq[allOpTypes[j]] = seq
          }
        }
      }
    
      e.conflicts1[replica][cmds[i].K] = opMapDep
      e.maxSeqPerKey1[cmds[i].K] = opMapSeq
    }
  }
  e.R.Stats.Max("conflicts_map_size", len(e.conflicts1[replica]))
}

func (e *EPaxosRMWHandler) updateAttributes(cmds []state.Command, seq int32, deps [DS]int32, replica int32, instance int32) (int32, [DS]int32, bool) {
  changed := false
  if !e.noConflicts {
    for q := 0; q < e.R.N; q++ {
      if e.R.Id != replica && int32(q) == replica {
        continue
      }
      for i := 0; i < len(cmds); i++ {
        keyMap, ok := e.conflicts1[q][cmds[i].K]
        if ok {
          highestInterf, ok := keyMap[cmds[i].Op]
          if ok && highestInterf > deps[q] {
            deps[q] = highestInterf
            if seq <= e.InstanceSpace[q][highestInterf].Seq {
              seq = e.InstanceSpace[q][highestInterf].Seq + 1
            }
            changed = true
          }
        }
      }
    }

    for i := 0; i < len(cmds); i++ {
      keyMap, ok := e.maxSeqPerKey1[cmds[i].K]
      if ok {
        maxSeq, ok := keyMap[cmds[i].Op]
        if ok && seq <= maxSeq {
          seq = maxSeq + 1
          changed = true
        }
      }
    }
  }
  e.R.Stats.Max("conflicts_map_size", len(e.conflicts1[replica]))
  return seq, deps, changed
}

/*func (e *EPaxosRMWHandler) updateConflicts(cmds []state.Command, replica int32, instance int32, seq int32) {
  for i := 0; i < len(cmds); i++ {
    if d, present := e.conflicts[replica][cmds[i].K]; present {
      if d < instance {
        e.conflicts[replica][cmds[i].K] = instance
      }
    } else {
            e.conflicts[replica][cmds[i].K] = instance
        }
    if s, present := e.maxSeqPerKey[cmds[i].K]; present {
      if s < seq {
        e.maxSeqPerKey[cmds[i].K] = seq
      }
    } else {
      e.maxSeqPerKey[cmds[i].K] = seq
    }
  }
}

func (e *EPaxosRMWHandler) updateAttributes(cmds []state.Command, seq int32, deps [DS]int32, replica int32, instance int32) (int32, [DS]int32, bool) {
  changed := false
  for q := 0; q < e.R.N; q++ {
    if e.R.Id != replica && int32(q) == replica {
      continue
    }
    for i := 0; i < len(cmds); i++ {
      if d, present := (e.conflicts[q])[cmds[i].K]; present {
        if d > deps[q] {
          deps[q] = d
          if seq <= e.InstanceSpace[q][d].Seq {
            seq = e.InstanceSpace[q][d].Seq + 1
          }
          changed = true
          break
        }
      }
    }
  }
  for i := 0; i < len(cmds); i++ {
    if s, present := e.maxSeqPerKey[cmds[i].K]; present {
      if seq <= s {
        changed = true
        seq = s + 1
      }
    }
  }

  return seq, deps, changed
}*/

func (e *EPaxosRMWHandler) mergeAttributes(seq1 int32, deps1 [DS]int32, seq2 int32, deps2 [DS]int32) (int32, [DS]int32, bool) {
  equal := true
  if seq1 != seq2 {
    dlog.Printf("[%d.%d] My seq %d not equal to other seq %d.\n", e.R.Id, seq1, seq1, seq2)
    equal = false
    if seq2 > seq1 {
      seq1 = seq2
    }
  }
  for q := 0; q < e.R.N; q++ {
    if int32(q) == e.R.Id {
      continue
    }
    if deps1[q] != deps2[q] {
      dlog.Printf("[%d.%d] My deps for %d not equal to %d's deps.\n", e.R.Id, seq1, seq1, q)
      equal = false
      if deps2[q] > deps1[q] {
        deps1[q] = deps2[q]
      }
    }
  }
  return seq1, deps1, equal
}

func equal(deps1 *[DS]int32, deps2 *[DS]int32) bool {
  for i := 0; i < len(deps1); i++ {
    if deps1[i] != deps2[i] {
      return false
    }
  }
  return true
}

func bfFromCommands(cmds []state.Command) *bloomfilter.Bloomfilter {
  if cmds == nil {
    return nil
  }

  bf := bloomfilter.NewPowTwo(bf_PT, BF_K)

  for i := 0; i < len(cmds); i++ {
    bf.AddUint64(uint64(cmds[i].K))
  }

  return bf
}

/**********************************************************************

                            PHASE 1

***********************************************************************/

func (e *EPaxosRMWHandler) handlePropose(propose *genericsmr.Propose) {
  //TODO!! Handle client retries

  batchSize := len(e.R.ProposeChan) + 1
  if batchSize > MAX_BATCH {
    batchSize = MAX_BATCH
  }

  instNo := e.crtInstance[e.R.Id]
  e.crtInstance[e.R.Id]++

  dlog.Printf("Starting instance %d\n", instNo)
  dlog.Printf("Batching %d\n", batchSize)


  cmds := make([]state.Command, batchSize)
  proposals := make([]*genericsmr.Propose, batchSize)
  gooseCopy8 := propose.Command // verification workaround (T1): copy through a local
  cmds[0] = gooseCopy8
  proposals[0] = propose
  for i := 1; i < batchSize; i++ {
    prop := <-e.R.ProposeChan
    dlog.Printf("[%d.%d] Starting instance for command %d.\n", e.R.Id, instNo, prop.CommandId)
    gooseCopy2 := prop.Command // verification workaround (T1): copy through a local
    cmds[i] = gooseCopy2
    proposals[i] = prop
  }

  e.startPhase1(e.R.Id, instNo, 0, proposals, cmds, batchSize)
}

func (e *EPaxosRMWHandler) startPhase1(replica int32, instance int32, ballot int32, proposals []*genericsmr.Propose, cmds []state.Command, batchSize int) {
  // gryff-star: EPaxos*'s submit (Fig. 3 l. 8-10): only the replica's own proposals, at the
  // initial ballot (a recovery never runs Phase 1 again); D = (seq, deps, base), the base being
  // the leader's store (notes/epaxos-optimized-quorum-plan.md §9.2)

  //init command attributes

  seq := int32(0)
  deps := e.nilDeps()

  seq, deps, _ = e.updateAttributes(cmds, seq, deps, replica, instance)
  base := gryffproto.ValTag{e.R.GetCurrentValue(cmds[0].K),
      *e.R.GetStoreMetadata(cmds[0].K).Tag}

  // the leader's own vote (l. 13-17 at itself): its PreAccept(id, c, D) delivered to itself
  inst := e.newInstance(replica, instance, cmds, ballot, epaxosproto.PREACCEPTED, seq, deps, base, ballot)
  inst.initCmds = cmds
  inst.initSeq = seq
  inst.initDeps = deps
  inst.initBase = base
  inst.lb = e.newLeaderBookkeeping(proposals, ballot)
  inst.lb.status = epaxosproto.PREACCEPTED
  inst.lb.cmds = cmds
  inst.lb.seq = seq
  inst.lb.deps = deps
  inst.lb.base = base
  e.InstanceSpace[replica][instance] = inst

  e.updateConflicts(cmds, replica, instance, seq)

  if seq >= e.maxSeq {
    e.maxSeq = seq + 1
  }

  e.recordInstanceMetadata(e.InstanceSpace[replica][instance])
  e.recordCommands(cmds)
  e.sync()

  e.bcastPreAccept(replica, instance, ballot, cmds, seq, deps, base)

  cpcounter += batchSize
}

// nilDeps: no dependency (-1 in every row of the deployment)
func (e *EPaxosRMWHandler) nilDeps() [DS]int32 {
  var deps [DS]int32
  for q := 0; q < e.R.N; q++ {
    deps[q] = -1
  }
  return deps
}

// newInstance is instance replica.instance with the given value, promise (ballot) and vbal, and
// no initial payload (initCmd = bottom).
func (e *EPaxosRMWHandler) newInstance(replica int32, instance int32, cmds []state.Command, ballot int32, status int8, seq int32, deps [DS]int32, base gryffproto.ValTag, vbal int32) *Instance {
  return &Instance{
    Cmds:     cmds,
    ballot:   ballot,
    Status:   status,
    Seq:      seq,
    Deps:     deps,
    Base:     base,
    Slot:     instance,
    Leader:   replica,
    vbal:     vbal,
    initSeq:  -1,
    initDeps: e.nilDeps(),
  }
}

// newInstanceDefault is an instance this replica knows nothing of: ballot 0, no value.
func (e *EPaxosRMWHandler) newInstanceDefault(replica int32, instance int32) *Instance {
  return e.newInstance(replica, instance, nil, 0, epaxosproto.NONE, -1, e.nilDeps(), gryffproto.ValTag{}, -1)
}

func (e *EPaxosRMWHandler) newLeaderBookkeeping(proposals []*genericsmr.Propose, ballot int32) *LeaderBookkeeping {
  return &LeaderBookkeeping{
    clientProposals: proposals,
    ballot:          ballot,
    status:          epaxosproto.NONE,
    allEqual:        true,
    seq:             -1,
    deps:            e.nilDeps(),
  }
}

// isPreAccepted: status is EPaxos*'s preaccepted phase (PREACCEPTED or PREACCEPTED_EQ).
func isPreAccepted(status int8) bool {
  return status == epaxosproto.PREACCEPTED || status == epaxosproto.PREACCEPTED_EQ
}

// abal is EPaxos*'s abal of a reported vbal: every initial ballot (and -1, none) is ballot 0.
func abal(vbal int32) int32 {
  if vbal < 0 || isInitialBallot(vbal) {
    return 0
  }
  return vbal
}

// inDeps: instance replica.instance belongs to the dependencies deps (deps[q] = d stands for
// instances q.0 .. q.d, as the executor reads them).
func inDeps(deps [DS]int32, replica int32, instance int32) bool {
  return instance <= deps[replica]
}

// isNop: cmds is the no-op (no command, as a recovery accepts it and a Commit delivers it).
func isNop(cmds []state.Command) bool {
  return cmds != nil && len(cmds) == 0
}

// storeBase is base raised to this replica's store of key k if that is newer (Gryff's
// pre-acceptor: Alg. 4 l. 5's merge of the replica's store).
func (e *EPaxosRMWHandler) storeBase(cmds []state.Command, base gryffproto.ValTag) gryffproto.ValTag {
  if len(cmds) == 0 {
    return base
  }
  tag := *e.R.GetStoreMetadata(cmds[0].K).Tag
  if tag.GreaterThan(base.T) {
    base.V = e.R.GetCurrentValue(cmds[0].K)
    base.T = tag
  }
  return base
}

// handlePreAccept is EPaxos*'s "when received PreAccept(id, c, D)" (Fig. 3 l. 11-18): pre the
// message's ballot is the initial one, bal[id] = 0 and phase[id] = initial; it records c as cmd
// and initCmd, D as initDep, and as dep its own attributes: D plus the conflicting instances it
// knows (seq, deps), the base raised to its store if newer. The raised base is recorded in its
// copy and its reply (the obligation of the plan's §9.2, review h132: else l. 57's equality would
// hold vacuously).
func (e *EPaxosRMWHandler) handlePreAccept(preAccept *gryffproto.PreAccept) {
  if preAccept.Seq >= e.maxSeq {
    e.maxSeq = preAccept.Seq + 1
  }

  if preAccept.Instance >= e.crtInstance[preAccept.Replica] {
    e.crtInstance[preAccept.Replica] = preAccept.Instance + 1
  }

  inst := e.InstanceSpace[preAccept.Replica][preAccept.Instance]
  if inst == nil {
    inst = e.newInstanceDefault(preAccept.Replica, preAccept.Instance)
    e.InstanceSpace[preAccept.Replica][preAccept.Instance] = inst
  }

  // pre: only the initial ballot sends PreAccepts, bal[id] = 0, phase[id] = initial; otherwise
  // no reply
  if !isInitialBallot(preAccept.Ballot) || !isInitialBallot(inst.ballot) || inst.Status != epaxosproto.NONE {
    return
  }

  seq, deps, _ := e.updateAttributes(preAccept.Command, preAccept.Seq, preAccept.Deps, preAccept.Replica, preAccept.Instance)
  base := e.storeBase(preAccept.Command, preAccept.Base)
  status := epaxosproto.PREACCEPTED
  if seq == preAccept.Seq && deps == preAccept.Deps && base == preAccept.Base {
    status = epaxosproto.PREACCEPTED_EQ
  }

  inst.Cmds = preAccept.Command
  inst.initCmds = preAccept.Command
  inst.initSeq = preAccept.Seq
  gooseCopy35 := preAccept.Deps // verification workaround (T1): copy through a local
  inst.initDeps = gooseCopy35
  gooseCopy30 := preAccept.Base // verification workaround (T1): copy through a local
  inst.initBase = gooseCopy30
  inst.Seq = seq
  inst.Deps = deps
  inst.Base = base
  inst.ballot = preAccept.Ballot
  inst.vbal = preAccept.Ballot
  inst.Status = status

  e.updateConflicts(preAccept.Command, preAccept.Replica, preAccept.Instance, preAccept.Seq)

  e.recordInstanceMetadata(inst)
  e.recordCommands(preAccept.Command)
  e.sync()

  e.replyPreAccept(preAccept.LeaderId,
    &gryffproto.PreAcceptReply{
      preAccept.Replica,
      preAccept.Instance,
      TRUE,
      inst.ballot,
      seq,
      deps,
      e.CommittedUpTo,
      base,
    })
}

// handlePreAcceptReply is EPaxos*'s "when received PreAcceptOK(id, D_q) from all q in Q" (Fig. 3
// l. 19-25): pre bal[id] = 0 (a leader that joined a recovery ballot never takes the fast path:
// l. 56's premise), phase[id] = preaccepted. Fast path (l. 22-23): n - e votes, the leader's
// included, every one equal to the initial attributes (seq, deps and base: Γ2), committed with
// them. Slow path (l. 24-25): the union of the votes, through Accept, once n - f have voted and
// either a vote differs or every PreAccept sent is answered.
func (e *EPaxosRMWHandler) handlePreAcceptReply(pareply *gryffproto.PreAcceptReply) {
  dlog.Printf("[%d.%d] Handling PreAcceptReply\n", pareply.Replica, pareply.Instance)
  inst := e.InstanceSpace[pareply.Replica][pareply.Instance]
  if inst == nil || inst.lb == nil {
    return
  }
  lb := inst.lb

  if !isInitialBallot(lb.ballot) || lb.status != epaxosproto.PREACCEPTED {
    // not the instance's initial leader (a recovery's bookkeeping), or decided (fix G18: one
    // value per ballot)
    return
  }
  if inst.ballot != lb.ballot || !isPreAccepted(inst.Status) {
    // bal[id] != 0: joined a recovery ballot (or committed here)
    return
  }
  if pareply.Ballot != lb.ballot || pareply.OK == FALSE {
    return
  }

  lb.preAcceptOKs++

  equal := pareply.Seq == inst.initSeq && pareply.Deps == inst.initDeps && pareply.Base == inst.initBase
  if !equal {
    lb.allEqual = false
    conflicted++
  }
  lb.seq, lb.deps, _ = e.mergeAttributes(lb.seq, lb.deps, pareply.Seq, pareply.Deps)
  if pareply.Base.T.GreaterThan(lb.base.T) {
    gooseCopy7 := pareply.Base // verification workaround (T1): copy through a local
    lb.base = gooseCopy7
  }

  // the fast path is still possible while every vote equals the initial attributes and the
  // PreAccepts sent can make n - e votes
  fastPossible := lb.allEqual && lb.preAcceptsSent >= e.fastPathQuorum()-1

  if lb.allEqual && lb.preAcceptOKs >= e.fastPathQuorum()-1 {
    // l. 23: Commit(0, id, cmd[id], D), D the initial attributes
    happy++
    dlog.Printf("Fast path for instance %d.%d\n", pareply.Replica, pareply.Instance)
    lb.seq = inst.initSeq
    gooseCopy36 := inst.initDeps // verification workaround (T1): copy through a local
    lb.deps = gooseCopy36
    gooseCopy31 := inst.initBase // verification workaround (T1): copy through a local
    lb.base = gooseCopy31
    e.R.Stats.Increment("fast_path")
    e.commitAsLeader(pareply.Replica, pareply.Instance)
  } else if lb.preAcceptOKs >= e.slowQuorum()-1 && (!fastPossible || lb.preAcceptOKs >= lb.preAcceptsSent) {
    // l. 25: Accept(0, id, cmd[id], D), D the union of the votes
    slow++
    dlog.Printf("[%d.%d] Slow path: allEqual=%v, preAcceptOKs=%d, fpq=%d.\n", pareply.Replica,
      pareply.Instance, lb.allEqual, lb.preAcceptOKs, e.fastPathQuorum())
    e.acceptAsLeader(pareply.Replica, pareply.Instance, lb.cmds, lb.seq, lb.deps, lb.base)
  }
}

// acceptAsLeader is "send Accept(b, id, c, D) to all" at the leader's ballot b (Fig. 3 l. 25, and
// Fig. 5's recovery Accepts): the leader accepts at once (its own AcceptOK).
func (e *EPaxosRMWHandler) acceptAsLeader(replica int32, instance int32, cmds []state.Command, seq int32, deps [DS]int32, base gryffproto.ValTag) {
  inst := e.InstanceSpace[replica][instance]
  lb := inst.lb
  lb.preparing = false
  lb.validating = false
  lb.waiting = false
  lb.status = epaxosproto.ACCEPTED
  lb.acceptOKs = 0
  lb.cmds = cmds
  lb.seq = seq
  lb.deps = deps
  lb.base = base

  inst.Cmds = cmds
  inst.Seq = seq
  inst.Deps = deps
  inst.Base = base
  inst.ballot = lb.ballot
  inst.vbal = lb.ballot // fix (G16): the leader accepts its own value at its ballot
  inst.Status = epaxosproto.ACCEPTED
  if instance >= e.crtInstance[replica] {
    e.crtInstance[replica] = instance + 1
  }
  // cmd[id] <- c: later PreAccepts of conflicting commands depend on id
  e.updateConflicts(cmds, replica, instance, seq)
  e.recordInstanceMetadata(inst)
  e.recordCommands(cmds)
  e.sync()

  e.bcastAccept(replica, instance, lb.ballot, cmds, seq, deps, base)
}

// commitAsLeader is "send Commit(b, id, c, D) to all" with the leader's (c, D) (lb's): the leader
// commits at once.
func (e *EPaxosRMWHandler) commitAsLeader(replica int32, instance int32) {
  inst := e.InstanceSpace[replica][instance]
  lb := inst.lb
  lb.preparing = false
  lb.validating = false
  lb.waiting = false
  lb.status = epaxosproto.COMMITTED
  lb.committedTime = time.Now()

  inst.Cmds = lb.cmds
  inst.Seq = lb.seq
  gooseCopy37 := lb.deps // verification workaround (T1): copy through a local
  inst.Deps = gooseCopy37
  gooseCopy32 := lb.base // verification workaround (T1): copy through a local
  inst.Base = gooseCopy32
  inst.ballot = lb.ballot
  inst.vbal = lb.ballot
  inst.Status = epaxosproto.COMMITTED
  if instance >= e.crtInstance[replica] {
    e.crtInstance[replica] = instance + 1
  }
  e.updateConflicts(inst.Cmds, replica, instance, inst.Seq)
  e.recordInstanceMetadata(inst)
  e.recordCommands(inst.Cmds)
  e.sync()

  e.committedHere(inst, replica)
  if lb.clientProposals != nil {
    // give clients the all clear (an RMW is answered after its execution)
    for i := 0; i < len(lb.clientProposals) && i < len(inst.Cmds); i++ {
      if !e.R.NeedsWaitForExecute(&inst.Cmds[i]) {
        e.R.ReplyProposeTS(
          &genericsmrproto.ProposeReplyTS{
            TRUE,
            lb.clientProposals[i].CommandId,
            state.NIL,
            lb.clientProposals[i].Timestamp},
          lb.clientProposals[i].Reply)
      }
    }
  }

  e.bcastCommit(replica, instance, inst.Cmds, inst.Seq, inst.Deps, inst.Base)
  e.checkWaiting()
}

// committedHere is what follows an instance's commit at this replica, whatever the path: the
// committed prefix of its row, and, at the instance's initial leader, the resubmission of its
// client proposals if the instance was committed as a no-op (EPaxos*, Fig. 8 l. 91-92; fix (G11)).
func (e *EPaxosRMWHandler) committedHere(inst *Instance, replica int32) {
  e.updateCommitted(replica)
  if replica == e.R.Id && isNop(inst.Cmds) && inst.lb != nil && inst.lb.clientProposals != nil {
    for _, p := range inst.lb.clientProposals {
      e.R.ProposeChan <- p
    }
    inst.lb.clientProposals = nil
  }
}

/**********************************************************************

                        PHASE 2

***********************************************************************/

// handleAccept is EPaxos*'s "when received Accept(b, id, c, D)" (Fig. 3 l. 26-33): pre bal[id] <=
// b; a committed instance is final here (no reply).
func (e *EPaxosRMWHandler) handleAccept(accept *gryffproto.EAccept) {
  // fix (G10): the instance is (Replica, Instance), whoever sent the Accept (a recovering replica
  // sends it for another replica's instance); the reply goes to the sender (LeaderId)
  inst := e.InstanceSpace[accept.Replica][accept.Instance]

  if accept.Seq >= e.maxSeq {
    e.maxSeq = accept.Seq + 1
  }

  if inst != nil && (inst.Status == epaxosproto.COMMITTED || inst.Status == epaxosproto.EXECUTED) {
    return
  }

  if accept.Instance >= e.crtInstance[accept.Replica] { // fix (G10)
    e.crtInstance[accept.Replica] = accept.Instance + 1
  }

  if inst == nil {
    inst = e.newInstanceDefault(accept.Replica, accept.Instance)
    e.InstanceSpace[accept.Replica][accept.Instance] = inst
  }

  if accept.Ballot < inst.ballot {
    e.replyAccept(accept.LeaderId, &epaxosproto.AcceptReply{accept.Replica, accept.Instance, FALSE, inst.ballot})
    return
  }
  inst.Status = epaxosproto.ACCEPTED
  // fix (G15, G16): accepting at a ballot promises it, and the value is adopted at it
  inst.ballot = accept.Ballot
  inst.vbal = accept.Ballot
  inst.Cmds = accept.Command // fix (G19): the accepted command, as its attributes
  inst.Seq = accept.Seq
  gooseCopy16 := accept.Deps // verification workaround (T1): copy through a local
  inst.Deps = gooseCopy16
  gooseCopy6 := accept.Base // verification workaround (T1): copy through a local
  inst.Base = gooseCopy6
  // gryff-star: cmd[id] <- c (l. 30): later PreAccepts of conflicting commands depend on id
  e.updateConflicts(accept.Command, accept.Replica, accept.Instance, accept.Seq)

  e.recordInstanceMetadata(inst)
  e.recordCommands(accept.Command)
  e.sync()

  e.replyAccept(accept.LeaderId,
    &epaxosproto.AcceptReply{
      accept.Replica,
      accept.Instance,
      TRUE,
      accept.Ballot})
}

// handleAcceptReply is EPaxos*'s "when received AcceptOK(b, id) from Q" (Fig. 3 l. 34-36): pre
// bal[id] = b, phase[id] = accepted, |Q| >= n - f (the leader's own vote included).
func (e *EPaxosRMWHandler) handleAcceptReply(areply *epaxosproto.AcceptReply) {
  inst := e.InstanceSpace[areply.Replica][areply.Instance]
  if inst == nil || inst.lb == nil {
    return
  }
  lb := inst.lb

  if lb.status != epaxosproto.ACCEPTED || inst.Status != epaxosproto.ACCEPTED {
    // not accepting, or committed (maybe executed) here: final
    return
  }
  if inst.ballot != lb.ballot || areply.Ballot != lb.ballot || areply.OK == FALSE {
    // promised a higher ballot, or another ballot's reply
    return
  }

  lb.acceptOKs++

  if lb.acceptOKs+1 >= e.slowQuorum() {
    dlog.Printf("[%d.%d] Committing on slow path.\n", areply.Replica, areply.Instance)
    e.R.Stats.Increment("slow_path")
    e.commitAsLeader(areply.Replica, areply.Instance)
  }
}

/**********************************************************************

                            COMMIT

***********************************************************************/

// handleCommit is EPaxos*'s "when received Commit(b, id, c, D)" (Fig. 3 l. 37-42): a committed
// instance is final here (every Commit carries the decided value, Agreement).
func (e *EPaxosRMWHandler) handleCommit(commit *gryffproto.ECommit) {
  dlog.Printf("[%d.%d] Received Commit.\n", commit.Replica, commit.Instance)
  inst := e.InstanceSpace[commit.Replica][commit.Instance]

  if commit.Seq >= e.maxSeq {
    e.maxSeq = commit.Seq + 1
  }

  if commit.Instance >= e.crtInstance[commit.Replica] {
    e.crtInstance[commit.Replica] = commit.Instance + 1
  }

  if inst != nil && (inst.Status == epaxosproto.COMMITTED || inst.Status == epaxosproto.EXECUTED) {
    // fix (G23): an executed copy stays executed (a late Commit carries the same value)
    return
  }

  if inst == nil {
    inst = e.newInstanceDefault(commit.Replica, commit.Instance)
    inst.vbal = 0
    e.InstanceSpace[commit.Replica][commit.Instance] = inst
  }
  inst.Cmds = commit.Command
  inst.Seq = commit.Seq
  gooseCopy5 := commit.Deps // verification workaround (T1): copy through a local
  inst.Deps = gooseCopy5
  // fix (G3): the committed base, as the commit's other attributes (every replica executes
  // the command from the base its leader committed)
  commitBase := commit.Base
  inst.Base = commitBase
  inst.Status = epaxosproto.COMMITTED
  if inst.lb != nil {
    inst.lb.status = epaxosproto.COMMITTED
  }

  e.updateConflicts(commit.Command, commit.Replica, commit.Instance, commit.Seq)
  e.committedHere(inst, commit.Replica)

  e.recordInstanceMetadata(inst)
  e.recordCommands(commit.Command)
  e.checkWaiting()
}

func (e *EPaxosRMWHandler) handleCommitShort(commit *epaxosproto.CommitShort) {
  inst := e.InstanceSpace[commit.Replica][commit.Instance]

  if commit.Instance >= e.crtInstance[commit.Replica] {
    e.crtInstance[commit.Replica] = commit.Instance + 1
  }

  if inst != nil {
    if inst.lb != nil && inst.lb.clientProposals != nil {
      //try command in a different instance
      for _, p := range inst.lb.clientProposals {
        e.R.ProposeChan <- p
      }
      inst.lb = nil
    }
    inst.Seq = commit.Seq
    gooseCopy4 := commit.Deps // verification workaround (T1): copy through a local
    inst.Deps = gooseCopy4
    inst.Status = epaxosproto.COMMITTED
  } else {
    e.InstanceSpace[commit.Replica][commit.Instance] = e.newInstance(commit.Replica, commit.Instance,
      nil, 0, epaxosproto.COMMITTED, commit.Seq, commit.Deps, gryffproto.ValTag{0, gryffproto.Tag{0, 0, 0}}, 0)

    if commit.Count == 0 {
      //checkpoint
      //update latest checkpoint info
      e.latestCPEPaxosRMWHandler = commit.Replica
      e.latestCPInstance = commit.Instance

      //discard dependency hashtables
      e.clearHashtables()
    }
  }
  e.updateCommitted(commit.Replica)

  e.recordInstanceMetadata(e.InstanceSpace[commit.Replica][commit.Instance])
}

/**********************************************************************

                RECOVERY ACTIONS (EPaxos*, Fig. 5)

***********************************************************************/

// recoverOK is this replica's RecoverOK(b, id, abal, cmd, dep, initDep, phase) for inst (Fig. 5
// l. 49): VBallot is abal (every initial ballot standing for 0), (Seq, Deps, Base) dep, (InitSeq,
// InitDeps, InitBase) initDep.
func (e *EPaxosRMWHandler) recoverOK(inst *Instance, replica int32, instance int32) *gryffproto.PrepareReply {
  return &gryffproto.PrepareReply{
    e.R.Id,
    replica,
    instance,
    TRUE,
    inst.ballot,
    inst.vbal,
    inst.Status,
    inst.Cmds,
    inst.Seq,
    inst.Deps,
    inst.Base,
    inst.initSeq,
    inst.initDeps,
    inst.initBase}
}

// startRecoveryForInstance is EPaxos*'s recover(id) (Fig. 5 l. 43-45): a ballot b owned by this
// replica above bal[id], Recover(b, id) to all, its own RecoverOK taken at once.
func (e *EPaxosRMWHandler) startRecoveryForInstance(replica int32, instance int32) {
  inst := e.InstanceSpace[replica][instance]
  if inst != nil && (inst.Status == epaxosproto.COMMITTED || inst.Status == epaxosproto.EXECUTED) {
    // fix (G21): committed here (the executor's request was late): nothing to recover
    return
  }
  if inst != nil && (inst.ballot >> 4) >= (math.MaxInt32 >> 4) {
    // fix (G39): no larger ballot exists (makeBallotLargerThan would wrap negative, lowering
    // the promise): recovery does not start
    return
  }
  if inst == nil {
    inst = e.newInstanceDefault(replica, instance)
    e.InstanceSpace[replica][instance] = inst
  }
  if instance >= e.crtInstance[replica] {
    e.crtInstance[replica] = instance + 1
  }

  var proposals []*genericsmr.Propose
  if inst.lb != nil {
    proposals = inst.lb.clientProposals
  }
  lb := e.newLeaderBookkeeping(proposals, e.makeBallotLargerThan(inst.ballot))
  inst.lb = lb

  // the coordinator joins its ballot (Recover's pre, bal[id] < b, holds) and answers itself
  inst.ballot = lb.ballot
  lb.prepareReplies = append(lb.prepareReplies, e.recoverOK(inst, replica, instance))
  lb.preparing = true

  e.bcastPrepare(replica, instance, lb.ballot)
}

// handlePrepare is EPaxos*'s "when received Recover(b, id)" (Fig. 5 l. 46-49): pre bal[id] < b,
// else no reply; it joins b and answers RecoverOK.
func (e *EPaxosRMWHandler) handlePrepare(prepare *epaxosproto.Prepare) {
  inst := e.InstanceSpace[prepare.Replica][prepare.Instance]
  if inst == nil {
    inst = e.newInstanceDefault(prepare.Replica, prepare.Instance)
    e.InstanceSpace[prepare.Replica][prepare.Instance] = inst
  }
  if prepare.Instance >= e.crtInstance[prepare.Replica] {
    e.crtInstance[prepare.Replica] = prepare.Instance + 1
  }

  if prepare.Ballot <= inst.ballot {
    return
  }
  inst.ballot = prepare.Ballot

  e.replyPrepare(prepare.LeaderId, e.recoverOK(inst, prepare.Replica, prepare.Instance))
}

// recoveryLB returns the instance's recovery bookkeeping if this replica leads a recovery of it
// at ballot b that it may continue (it has promised no higher ballot, the instance is not
// committed here), or nil.
func (e *EPaxosRMWHandler) recoveryLB(replica int32, instance int32, b int32) *LeaderBookkeeping {
  inst := e.InstanceSpace[replica][instance]
  if inst == nil || inst.lb == nil {
    return nil
  }
  lb := inst.lb
  if lb.ballot != b || isInitialBallot(b) {
    return nil
  }
  if inst.ballot > lb.ballot || inst.Status == epaxosproto.COMMITTED || inst.Status == epaxosproto.EXECUTED {
    // promised a higher ballot, or committed (maybe executed) here: final
    lb.preparing = false
    lb.validating = false
    lb.waiting = false
    return nil
  }
  return lb
}

// handlePrepareReply is EPaxos*'s "when received RecoverOK(b, id, ...) from all q in Q" (Fig. 5
// l. 50-80): Q is the first n - f distinct acceptors to answer (the coordinator first). A
// RecoverOK arriving later (from q not in Q) is kept for the wait's l. 76.
func (e *EPaxosRMWHandler) handlePrepareReply(preply *gryffproto.PrepareReply) {
  lb := e.recoveryLB(preply.Replica, preply.Instance, preply.Ballot)
  if lb == nil || preply.OK == FALSE {
    return
  }
  if !lb.preparing && !lb.validating && !lb.waiting {
    return
  }
  // a quorum is a set of distinct acceptors
  for _, x := range lb.prepareReplies {
    if x.AcceptorId == preply.AcceptorId {
      return
    }
  }
  lb.prepareReplies = append(lb.prepareReplies, preply)

  if lb.waiting {
    e.checkWaiting()
    return
  }
  if !lb.preparing || len(lb.prepareReplies) < e.slowQuorum() {
    return
  }
  lb.preparing = false
  lb.qSize = len(lb.prepareReplies)
  e.recoverFromQuorum(preply.Replica, preply.Instance)
  e.checkWaiting()
}

// inQuorum: replica q answered the recovery's RecoverOK quorum Q.
func (lb *LeaderBookkeeping) inQuorum(q int32) bool {
  for i := 0; i < lb.qSize; i++ {
    if lb.prepareReplies[i].AcceptorId == q {
      return true
    }
  }
  return false
}

// recoverFromQuorum is Fig. 5 l. 52-60 and 80 over the RecoverOK quorum Q.
func (e *EPaxosRMWHandler) recoverFromQuorum(replica int32, instance int32) {
  inst := e.InstanceSpace[replica][instance]
  lb := inst.lb

  // l. 52: b_max, the highest abal in Q; l. 53: U, the replies with abal = b_max
  bmax := int32(0)
  for i := 0; i < lb.qSize; i++ {
    if a := abal(lb.prepareReplies[i].VBallot); a > bmax {
      bmax = a
    }
  }
  var committedRep *gryffproto.PrepareReply
  var acceptedRep *gryffproto.PrepareReply
  for i := 0; i < lb.qSize; i++ {
    x := lb.prepareReplies[i]
    if abal(x.VBallot) != bmax {
      continue
    }
    if (x.Status == epaxosproto.COMMITTED || x.Status == epaxosproto.EXECUTED) && committedRep == nil {
      committedRep = x
    }
    if x.Status == epaxosproto.ACCEPTED && acceptedRep == nil {
      acceptedRep = x
    }
  }

  if committedRep != nil {
    // l. 54: Commit(b, id, c_q, dep_q)
    lb.cmds = committedRep.Command
    lb.seq = committedRep.Seq
    gooseCopy41 := committedRep.Deps // verification workaround (T1): copy through a local
    lb.deps = gooseCopy41
    gooseCopy40 := committedRep.Base // verification workaround (T1): copy through a local
    lb.base = gooseCopy40
    e.commitAsLeader(replica, instance)
    return
  }
  if acceptedRep != nil {
    // l. 55: Accept(b, id, c_q, dep_q)
    e.acceptAsLeader(replica, instance, acceptedRep.Command, acceptedRep.Seq, acceptedRep.Deps, acceptedRep.Base)
    return
  }
  if lb.inQuorum(replica) {
    // l. 56: the initial leader is in Q, so the instance did not take the fast path
    e.acceptNop(replica, instance)
    return
  }

  // l. 57-58: R, the replies of Q pre-accepted with their initial attributes (seq, deps and
  // base: a pre-acceptor's copy holds the base it raised, so one that saw a newer store is not
  // in R)
  var chosen *gryffproto.PrepareReply
  rmax := 0
  for i := 0; i < lb.qSize; i++ {
    x := lb.prepareReplies[i]
    if isPreAccepted(x.Status) && x.Seq == x.InitSeq && x.Deps == x.InitDeps && x.Base == x.InitBase {
      rmax++
      if chosen == nil {
        chosen = x
      }
    }
  }
  if chosen == nil || rmax < lb.qSize-e.fastE {
    // l. 80
    e.acceptNop(replica, instance)
    return
  }

  // l. 59-61: |R_max|; Validate(b, id, c, D) to Q, this replica's own ValidateOK at once
  lb.rmax = rmax
  lb.cmds = chosen.Command
  lb.seq = chosen.Seq
  gooseCopy38 := chosen.Deps // verification workaround (T1): copy through a local
  lb.deps = gooseCopy38
  gooseCopy33 := chosen.Base // verification workaround (T1): copy through a local
  lb.base = gooseCopy33
  lb.validating = true
  lb.validateOKs = make([]bool, e.R.N)
  lb.nValidateOKs = 0
  lb.invReplica = nil
  lb.invInstance = nil
  lb.invStatus = nil

  own := e.validateHere(inst, replica, instance, lb.ballot, lb.cmds, lb.seq, lb.deps, lb.base)
  v := &gryffproto.Validate{e.R.Id, replica, instance, lb.ballot, lb.cmds, lb.seq, lb.deps, lb.base}
  for i := 0; i < lb.qSize; i++ {
    q := lb.prepareReplies[i].AcceptorId
    if q != e.R.Id {
      e.R.SendMsg(q, e.validateRPC, v)
    }
  }
  e.handleValidateOK(own)
}

// validateHere is "when received Validate(b, id, c, D)" at this replica once its pre (bal[id] =
// b) holds (Fig. 5 l. 83-86): it stores c as cmd and initCmd and D as initDep, and returns its
// ValidateOK(b, id, I). I is computed over deps only (Gryff's writes are not commands).
func (e *EPaxosRMWHandler) validateHere(inst *Instance, replica int32, instance int32, ballot int32, cmds []state.Command, seq int32, deps [DS]int32, base gryffproto.ValTag) *gryffproto.ValidateOK {
  reply := &gryffproto.ValidateOK{e.R.Id, replica, instance, ballot, make([]int32, 0), make([]int32, 0), make([]int32, 0)}
  e.invalidating(reply, replica, instance, cmds, deps)

  if inst.Status != epaxosproto.COMMITTED && inst.Status != epaxosproto.EXECUTED {
    // l. 83, cmd[id] <- c, except on a copy committed here: Gryff's Commit carries no ballot, so a
    // Commit of a higher ballot leaves bal[id] = b and the Validate's pre holds (EPaxos*'s
    // Commit sets bal[id]); the committed command stays (it is the one executed)
    inst.Cmds = cmds
  }
  inst.initCmds = cmds
  inst.initSeq = seq
  inst.initDeps = deps
  inst.initBase = base
  if instance >= e.crtInstance[replica] {
    e.crtInstance[replica] = instance + 1
  }
  // cmd[id] <- c: later PreAccepts of conflicting commands depend on id
  e.updateConflicts(cmds, replica, instance, seq)
  return reply
}

// invalidating adds to reply the set I of Fig. 5 l. 86 for the recovery of replica.instance with
// payload cmds and dependencies deps: every other instance id' not in deps such that, if id' is
// committed here, its payload is not a no-op, conflicts with cmds and does not depend on the
// instance, and otherwise its initial payload is known, conflicts with cmds, and its initial
// dependencies do not hold the instance.
func (e *EPaxosRMWHandler) invalidating(reply *gryffproto.ValidateOK, replica int32, instance int32, cmds []state.Command, deps [DS]int32) {
  for q := int32(0); q < int32(e.R.N); q++ {
    for i := deps[q] + 1; i < e.crtInstance[q] && int(i) < len(e.InstanceSpace[q]); i++ {
      if i < 0 || (q == replica && i == instance) {
        continue
      }
      other := e.InstanceSpace[q][i]
      if other == nil {
        continue
      }
      add := false
      if other.Status == epaxosproto.COMMITTED || other.Status == epaxosproto.EXECUTED {
        add = len(other.Cmds) > 0 && state.ConflictBatch(other.Cmds, cmds) && !inDeps(other.Deps, replica, instance)
      } else {
        add = other.initCmds != nil && state.ConflictBatch(other.initCmds, cmds) && !inDeps(other.initDeps, replica, instance)
      }
      if add {
        reply.IReplica = append(reply.IReplica, q)
        reply.IInstance = append(reply.IInstance, i)
        reply.IStatus = append(reply.IStatus, int32(other.Status))
      }
    }
  }
}

// handleValidate is EPaxos*'s "when received Validate(b, id, c, D)" (Fig. 5 l. 81-87): pre
// bal[id] = b.
func (e *EPaxosRMWHandler) handleValidate(v *gryffproto.Validate) {
  inst := e.InstanceSpace[v.Replica][v.Instance]
  if inst == nil || inst.ballot != v.Ballot {
    return
  }
  e.R.SendMsg(v.LeaderId, e.validateOKRPC, e.validateHere(inst, v.Replica, v.Instance, v.Ballot, v.Command, v.Seq, v.Deps, v.Base))
}

// handleValidateOK is EPaxos*'s "wait until received ValidateOK(b, id, I_q) from all q in Q" and
// what follows (Fig. 5 l. 61-68).
func (e *EPaxosRMWHandler) handleValidateOK(vok *gryffproto.ValidateOK) {
  lb := e.recoveryLB(vok.Replica, vok.Instance, vok.Ballot)
  if lb == nil || !lb.validating {
    return
  }
  if vok.AcceptorId < 0 || int(vok.AcceptorId) >= e.R.N || !lb.inQuorum(vok.AcceptorId) || lb.validateOKs[vok.AcceptorId] {
    return
  }
  lb.validateOKs[vok.AcceptorId] = true
  lb.nValidateOKs++

  // l. 62: I, the union of the I_q
  for k := 0; k < len(vok.IReplica) && k < len(vok.IInstance) && k < len(vok.IStatus); k++ {
    lb.addInvalidating(vok.IReplica[k], vok.IInstance[k], vok.IStatus[k])
  }

  if lb.nValidateOKs < lb.qSize {
    return
  }
  lb.validating = false

  if len(lb.invReplica) == 0 {
    // l. 63-64: no invalidating instance
    e.acceptAsLeader(vok.Replica, vok.Instance, lb.cmds, lb.seq, lb.deps, lb.base)
    return
  }
  anyCommitted := false
  coordOutside := false
  for k := 0; k < len(lb.invReplica); k++ {
    if lb.invStatus[k] >= int32(epaxosproto.COMMITTED) {
      anyCommitted = true
    }
    if !lb.inQuorum(lb.invReplica[k]) {
      coordOutside = true
    }
  }
  if anyCommitted || (lb.rmax == lb.qSize-e.fastE && coordOutside) {
    // l. 65-66: an invalidating instance, or (Lemma 11) |R_max| = |Q| - e and the initial
    // leader of a potentially invalidating instance is not in Q
    e.acceptNop(vok.Replica, vok.Instance)
    return
  }

  // l. 68-69: Waiting(id, |R_max|) to all, then wait; this replica takes its own at once (its
  // other recoveries may wait on this instance, l. 74)
  lb.waiting = true
  w := &gryffproto.Waiting{vok.Replica, vok.Instance, int32(lb.rmax)}
  if inst := e.InstanceSpace[vok.Replica][vok.Instance]; w.K > inst.waitingK {
    inst.waitingK = w.K
  }
  for q := int32(0); q < int32(e.R.N); q++ {
    if q != e.R.Id && e.R.Alive[q] {
      e.R.SendMsg(q, e.waitingRPC, w)
    }
  }
  e.waitingRecoveries = append(e.waitingRecoveries, &instanceId{vok.Replica, vok.Instance})
  e.checkWaiting()
}

// addInvalidating adds instance q.i with the reported status to the recovery's set I (once, with
// the highest status reported).
func (lb *LeaderBookkeeping) addInvalidating(q int32, i int32, status int32) {
  for k := 0; k < len(lb.invReplica); k++ {
    if lb.invReplica[k] == q && lb.invInstance[k] == i {
      if status > lb.invStatus[k] {
        lb.invStatus[k] = status
      }
      return
    }
  }
  lb.invReplica = append(lb.invReplica, q)
  lb.invInstance = append(lb.invInstance, i)
  lb.invStatus = append(lb.invStatus, status)
}

// handleWaiting records that Waiting(id', k') was received (Fig. 5 l. 74's premise): the largest
// k' received for each instance.
func (e *EPaxosRMWHandler) handleWaiting(w *gryffproto.Waiting) {
  if w.Replica < 0 || int(w.Replica) >= e.R.N || w.Instance < 0 || int(w.Instance) >= len(e.InstanceSpace[w.Replica]) {
    return
  }
  inst := e.InstanceSpace[w.Replica][w.Instance]
  if inst == nil {
    inst = e.newInstanceDefault(w.Replica, w.Instance)
    e.InstanceSpace[w.Replica][w.Instance] = inst
  }
  if w.K > inst.waitingK {
    inst.waitingK = w.K
  }
  e.checkWaiting()
}

// checkWaiting re-evaluates the wait of every recovery waiting at l. 69 (Fig. 5 l. 69-79), until
// none can proceed.
func (e *EPaxosRMWHandler) checkWaiting() {
  for progress := true; progress; {
    progress = false
    var still []*instanceId
    for _, iid := range e.waitingRecoveries {
      lb := e.InstanceSpace[iid.replica][iid.instance].lb
      if lb == nil || !lb.waiting || e.recoveryLB(iid.replica, iid.instance, lb.ballot) == nil {
        progress = true
        continue
      }
      if e.endWait(iid.replica, iid.instance) {
        progress = true
        continue
      }
      still = append(still, iid)
    }
    e.waitingRecoveries = still
  }
}

// endWait decides the wait of the recovery of replica.instance if one of its cases holds, and
// returns whether it did.
func (e *EPaxosRMWHandler) endWait(replica int32, instance int32) bool {
  lb := e.InstanceSpace[replica][instance].lb

  // l. 76-79: a RecoverOK of ballot b from q not in Q, committed, accepted, or from the initial
  // leader
  for j := lb.qSize; j < len(lb.prepareReplies); j++ {
    x := lb.prepareReplies[j]
    if x.Status == epaxosproto.COMMITTED || x.Status == epaxosproto.EXECUTED {
      lb.cmds = x.Command
      lb.seq = x.Seq
      gooseCopy39 := x.Deps // verification workaround (T1): copy through a local
      lb.deps = gooseCopy39
      gooseCopy34 := x.Base // verification workaround (T1): copy through a local
      lb.base = gooseCopy34
      e.commitAsLeader(replica, instance)
      return true
    }
    if x.Status == epaxosproto.ACCEPTED {
      e.acceptAsLeader(replica, instance, x.Command, x.Seq, x.Deps, x.Base)
      return true
    }
    if x.AcceptorId == replica {
      e.acceptNop(replica, instance)
      return true
    }
  }

  allResolved := true
  for k := 0; k < len(lb.invReplica); k++ {
    other := e.InstanceSpace[lb.invReplica[k]][lb.invInstance[k]]
    if other == nil || (other.Status != epaxosproto.COMMITTED && other.Status != epaxosproto.EXECUTED) {
      allResolved = false
      continue
    }
    if !isNop(other.Cmds) && !inDeps(other.Deps, replica, instance) {
      // l. 70-71: an instance of I committed here, not a no-op, without the instance in its
      // dependencies
      e.acceptNop(replica, instance)
      return true
    }
  }
  if allResolved {
    // l. 72-73: every instance of I committed here, as a no-op or depending on the instance
    e.acceptAsLeader(replica, instance, lb.cmds, lb.seq, lb.deps, lb.base)
    return true
  }
  for k := 0; k < len(lb.invReplica); k++ {
    other := e.InstanceSpace[lb.invReplica[k]][lb.invInstance[k]]
    if other != nil && int(other.waitingK) > e.slowQuorum()-e.fastE {
      // l. 74-75: Waiting(id', k') received for an instance of I, k' > n - f - e (Lemma 12)
      e.acceptNop(replica, instance)
      return true
    }
  }
  return false
}

// acceptNop is "send Accept(b, id, Nop, {}) to all": the no-op has no command and no dependency
// (fix (G44): a no-op is an empty command list, as a Commit delivers it, not an unknown one)
func (e *EPaxosRMWHandler) acceptNop(replica int32, instance int32) {
  e.acceptAsLeader(replica, instance, []state.Command{}, 0, e.nilDeps(), gryffproto.ValTag{0, gryffproto.Tag{0, 0, 0}})
}

func (e *EPaxosRMWHandler) executeOverwrite(eo *ExecuteOverwrite) {
  e.R.HandleOverwrite(eo.K, eo.V, eo.T)
  executed := &gryffproto.Executed{eo.Leader, eo.Slot}
  if eo.Leader == e.R.Id {
    // we are the leader
    dlog.Printf("Executed own instance %d.%d.\n", eo.Leader, eo.Slot)
    e.handleExecuted(executed)
  } else {
    // notify the leader we executed
    e.replyExecuted(eo.Leader, executed)
  }
}

func (e *EPaxosRMWHandler) handleExecuted(ex *gryffproto.Executed) {
  inst := e.InstanceSpace[ex.Replica][ex.Instance]
  if inst == nil || inst.lb == nil {
    return
  }
  e.incrementNumReplicasExecuted(inst)
}


func (e *EPaxosRMWHandler) incrementNumReplicasExecuted(w *Instance) {
  if len(w.lb.clientProposals) == 0 {
    // gryff-star: no client of this replica's waits on the instance (a recovery's bookkeeping, or
    // proposals resubmitted after a no-op)
    return
  }
  atomic.AddInt32(&w.lb.numReplicasExecuted, 1)
  if !w.lb.repliedClient && w.lb.numReplicasExecuted >= int32(e.R.N / 2 + 1) {
    dlog.Printf("%d executed %d.%d. Repsponding to client.\n", w.lb.numReplicasExecuted,
        w.Leader, w.Slot)
    w.lb.repliedClient = true
    // fix (G43): the reply answers the client's own proposal (its expected value); the leader's
    // copy may still hold another value (e.g. an accepted no-op) while the chosen one executed
    e.R.completeRMWWriter(w.lb.clientProposals[0].CommandId,
      w.lb.clientProposals[0].Reply, w.lb.clientProposals[0].Command.OldValue)
  }
}
