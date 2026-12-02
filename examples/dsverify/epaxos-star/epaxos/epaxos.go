package epaxos

import (
	"encoding/binary"
	"io"
	"sync"
	"time"

	"github.com/imdea-software/swiftpaxos-epaxos/config"
	"github.com/imdea-software/swiftpaxos-epaxos/dlog"
	"github.com/imdea-software/swiftpaxos-epaxos/replica"
	"github.com/imdea-software/swiftpaxos-epaxos/replica/defs"
	fastrpc "github.com/imdea-software/swiftpaxos-epaxos/rpc"
	"github.com/imdea-software/swiftpaxos-epaxos/state"
)

const MAX_INSTANCE = 10 * 1024 * 1024

// maxBallot is math.MaxInt32, the largest ballot an int32 holds (local: Perennial's model of
// package math leaves MaxInt32 without a value).
const maxBallot = 1<<31 - 1

const MAX_DEPTH_DEP = 10
const TRUE = uint8(1)
const FALSE = uint8(0)
const ADAPT_TIME_SEC = 10

const COMMIT_GRACE_PERIOD = 10 * 1e9 // 10 second(s)

const BF_K = 4
const BF_M_N = 32.0

const HT_INIT_SIZE = 200000

// main differences with the original code base
// - fix N=3 case
// - add vbal variable (TLA spec. is wrong)
// - remove checkpoints (need to fix them first)
// - remove short commits (with N>7 propagating committed dependencies is necessary)
// - must run with thriftiness on (recovery is incorrect otherwise)
// - when conflicts are transitive skip waiting prior commuting commands

type Replica struct {
	*replica.Replica
	prepareChan        chan fastrpc.Serializable
	preAcceptChan      chan fastrpc.Serializable
	acceptChan         chan fastrpc.Serializable
	commitChan         chan fastrpc.Serializable
	prepareReplyChan   chan fastrpc.Serializable
	preAcceptReplyChan chan fastrpc.Serializable
	preAcceptOKChan    chan fastrpc.Serializable
	acceptReplyChan    chan fastrpc.Serializable
	validateChan       chan fastrpc.Serializable
	validateOKChan     chan fastrpc.Serializable
	waitingChan        chan fastrpc.Serializable
	prepareRPC         uint8
	prepareReplyRPC    uint8
	preAcceptRPC       uint8
	preAcceptReplyRPC  uint8
	acceptRPC          uint8
	acceptReplyRPC     uint8
	commitRPC          uint8
	validateRPC        uint8
	validateOKRPC      uint8
	waitingRPC         uint8
	// the space of all instances (used and not yet used)
	InstanceSpace [][]*Instance
	// highest active instance numbers that this replica knows about
	crtInstance []int32
	// highest committed instance per replica that this replica knows about
	CommittedUpTo []int32
	// instance up to which all commands have been executed (including iteslf)
	ExecedUpTo []int32
	exec       *Exec
	conflicts  []map[state.Key]*InstPair
	// per row, the last instance holding a SCAN and the last holding a PUT (fix S1: a SCAN
	// interferes with a PUT of any key in its range, state.Conflict; a SCAN depends on every row's
	// last PUT and a PUT on every row's last SCAN, a superset of the interfering ones)
	lastScan         []int32
	lastPut          []int32
	maxSeqPerKey     map[state.Key]int32
	maxSeq           int32
	latestCPReplica  int32
	latestCPInstance int32
	// for synchronizing when sending replies to clients
	// from multiple go-routines
	clientMutex        *sync.Mutex
	instancesToRecover chan *instanceId
	// does this replica think it is the leader
	IsLeader      bool
	maxRecvBallot int32
	batchWait     int
	transconf     bool
	// protects the instances and the rest of the replica's protocol state (InstanceSpace and
	// each Instance, crtInstance, CommittedUpTo, ExecedUpTo, conflicts, maxSeq*, IsLeader,
	// maxRecvBallot, ...): the run loop holds it while it handles an event, the executor for
	// each root's search of a scan (not for the whole scan), BeTheLeader to set IsLeader.
	// Lock order: lock, then r.M.
	lock *sync.Mutex
	// formerly package variables (one replica per process): the batching and statistics
	// clocks' channels and the checkpoint marker and counter
	fastClockChan chan bool
	slowClockChan chan bool
	cpMarker      []state.Command
	cpcounter     int
	// EPaxos*'s f (quorums of n - f) and e (fast quorums of n - e): configureQuorums
	quorumF int
	fastE   int
	// EPaxos* recoveries of this replica waiting for their potentially invalidating instances
	// (Fig. 5 line 27)
	waitingRecoveries []*instanceId
}

type InstPair struct {
	last      int32
	lastWrite int32
}

type Instance struct {
	Cmds           []state.Command
	bal, vbal      int32
	Status         int8
	Seq            int32
	Deps           []int32
	lb             *LeaderBookkeeping
	Index, Lowlink int
	bfilter        any
	proposeTime    int64
	id             *instanceId
	// EPaxos*'s initCmd and initDep (Fig. 3 lines 7-8, Fig. 5 lines 42-43): the payload and the
	// dependencies (seq, deps) of the instance's PreAccept or of the last Validate received; nil
	// initCmds is the paper's bottom
	initCmds []state.Command
	initSeq  int32
	initDeps []int32
	// the largest k of a Waiting(id, k) received for the instance (Fig. 5 line 32)
	waitingK int32
}

type instanceId struct {
	replica  int32
	instance int32
}

type LeaderBookkeeping struct {
	clientProposals []*defs.GPropose
	ballot          int32
	preAcceptOKs    int
	// every PreAccept vote so far equals the initial dependencies (Fig. 3 line 15)
	allEqual        bool
	acceptOKs       int
	committedDeps   []int32
	prepareReplies  []*PrepareReply
	lastTriedBallot int32
	cmds            []state.Command
	status          int8
	seq             int32
	deps            []int32
	preAcceptsSent  int
	// EPaxos* recovery (Fig. 5) at ballot lastTriedBallot: collecting RecoverOKs (preparing),
	// collecting ValidateOKs (validating), or waiting at line 27 (waiting). The recovery quorum
	// Q is prepareReplies[0:qSize]; later RecoverOKs follow it. rmax is |R_max|; inv* is the set
	// I of (potentially) invalidating instances with their reported status; validateOKs[q]: q's
	// ValidateOK is in.
	preparing    bool
	validating   bool
	waiting      bool
	qSize        int
	rmax         int
	validateOKs  []bool
	nValidateOKs int
	invReplica   []int32
	invInstance  []int32
	invStatus    []int32
}

func New(alias string, id int, peerAddrList []string, exec, beacon, durable bool, batchWait int, transconf bool, failures int, conf *config.Config, logger *dlog.Logger) *Replica {
	r := &Replica{
		replica.New(alias, id, failures, peerAddrList, true, exec, false, conf, logger),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE*3),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE*3),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE*2),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE),
		make(chan fastrpc.Serializable, defs.CHAN_BUFFER_SIZE),
		0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
		make([][]*Instance, len(peerAddrList)),
		make([]int32, len(peerAddrList)),
		make([]int32, len(peerAddrList)),
		make([]int32, len(peerAddrList)),
		nil,
		make([]map[state.Key]*InstPair, len(peerAddrList)),
		make([]int32, len(peerAddrList)),
		make([]int32, len(peerAddrList)),
		make(map[state.Key]int32),
		0,
		0,
		-1,
		new(sync.Mutex),
		make(chan *instanceId, defs.CHAN_BUFFER_SIZE),
		false,
		-1,
		batchWait,
		transconf,
		new(sync.Mutex),
		nil,
		nil,
		nil,
		0,
		0,
		0,
		nil,
	}

	r.Beacon = beacon
	r.Durable = durable
	fastQuorum := 0
	if conf != nil {
		fastQuorum = conf.FastQuorum
	}
	r.configureQuorums(failures, fastQuorum)

	for i := 0; i < r.N; i++ {
		r.InstanceSpace[i] = make([]*Instance, MAX_INSTANCE) // FIXME
		r.crtInstance[i] = -1
		r.ExecedUpTo[i] = -1
		r.CommittedUpTo[i] = -1
		r.conflicts[i] = make(map[state.Key]*InstPair, HT_INIT_SIZE)
		r.lastScan[i] = -1
		r.lastPut[i] = -1
	}

	r.exec = &Exec{r: r, stack: make([]*Instance, 0, 100)}

	r.cpMarker = make([]state.Command, 0)

	//register RPCs
	r.prepareRPC = r.RPC.Register(new(Prepare), r.prepareChan)
	r.prepareReplyRPC = r.RPC.Register(new(PrepareReply), r.prepareReplyChan)
	r.preAcceptRPC = r.RPC.Register(new(PreAccept), r.preAcceptChan)
	r.preAcceptReplyRPC = r.RPC.Register(new(PreAcceptReply), r.preAcceptReplyChan)
	r.acceptRPC = r.RPC.Register(new(Accept), r.acceptChan)
	r.acceptReplyRPC = r.RPC.Register(new(AcceptReply), r.acceptReplyChan)
	r.commitRPC = r.RPC.Register(new(Commit), r.commitChan)
	r.validateRPC = r.RPC.Register(new(Validate), r.validateChan)
	r.validateOKRPC = r.RPC.Register(new(ValidateOK), r.validateOKChan)
	r.waitingRPC = r.RPC.Register(new(Waiting), r.waitingChan)

	r.Stats.M["weird"], r.Stats.M["conflicted"], r.Stats.M["slow"], r.Stats.M["fast"], r.Stats.M["totalCommitTime"], r.Stats.M["totalBatching"], r.Stats.M["totalBatchingSize"] = 0, 0, 0, 0, 0, 0, 0
	r.Stats.M["recoveries"], r.Stats.M["nops"] = 0, 0

	go r.run()

	return r
}

func (r *Replica) recordInstanceMetadata(inst *Instance) {
	if !r.Durable {
		return
	}

	b := make([]byte, 9+r.N*4)
	binary.LittleEndian.PutUint32(b[0:4], uint32(inst.bal))
	binary.LittleEndian.PutUint32(b[0:4], uint32(inst.vbal))
	b[4] = byte(inst.Status)
	binary.LittleEndian.PutUint32(b[5:9], uint32(inst.Seq))
	l := 9
	for _, dep := range inst.Deps {
		binary.LittleEndian.PutUint32(b[l:l+4], uint32(dep))
		l += 4
	}
	r.StableStore.Write(b[:])
}

func (r *Replica) recordCommands(cmds []state.Command) {
	if !r.Durable {
		return
	}

	if cmds == nil {
		return
	}
	for i := 0; i < len(cmds); i++ {
		cmds[i].Marshal(io.Writer(r.StableStore))
	}
}

func (r *Replica) sync() {
	if !r.Durable {
		return
	}

	r.StableStore.Sync()
}

func (r *Replica) fastClock() {
	for !r.Shutdown {
		time.Sleep(time.Duration(r.batchWait) * time.Millisecond)
		r.fastClockChan <- true
	}
}
func (r *Replica) slowClock() {
	for !r.Shutdown {
		time.Sleep(150 * time.Millisecond)
		r.slowClockChan <- true
	}
}

func (r *Replica) stopAdapting() {
	time.Sleep(1000 * 1000 * 1000 * ADAPT_TIME_SEC)
	r.Beacon = false
	time.Sleep(1000 * 1000 * 1000)

	for i := 0; i < r.N-1; i++ {
		min := i
		for j := i + 1; j < r.N-1; j++ {
			if r.Ewma[r.PreferredPeerOrder[j]] < r.Ewma[r.PreferredPeerOrder[min]] {
				min = j
			}
		}
		aux := r.PreferredPeerOrder[i]
		r.PreferredPeerOrder[i] = r.PreferredPeerOrder[min]
		r.PreferredPeerOrder[min] = aux
	}

	r.Println(r.PreferredPeerOrder)
}

func (r *Replica) BatchingEnabled() bool {
	return r.batchWait > 0
}

func (r *Replica) run() {
	r.ConnectToPeers()

	r.ComputeClosestPeers()

	if r.Exec {
		go r.executeCommands()
	}

	r.slowClockChan = make(chan bool, 1)
	r.fastClockChan = make(chan bool, 1)
	go r.slowClock()

	if r.BatchingEnabled() {
		go r.fastClock()
	}

	if r.Beacon {
		go r.stopAdapting()
	}

	onOffProposeChan := r.ProposeChan

	go r.WaitForClientConnections()

	for !r.Shutdown {

		select {

		case propose := <-onOffProposeChan:
			r.lock.Lock()
			r.handlePropose(propose)
			r.lock.Unlock()
			if r.BatchingEnabled() {
				onOffProposeChan = nil
			}
			break

		case <-r.fastClockChan:
			onOffProposeChan = r.ProposeChan
			break

		case prepareS := <-r.prepareChan:
			prepare := prepareS.(*Prepare)
			r.lock.Lock()
			r.handlePrepare(prepare)
			r.lock.Unlock()
			break

		case preAcceptS := <-r.preAcceptChan:
			preAccept := preAcceptS.(*PreAccept)
			r.lock.Lock()
			r.handlePreAccept(preAccept)
			r.lock.Unlock()
			break

		case acceptS := <-r.acceptChan:
			accept := acceptS.(*Accept)
			r.lock.Lock()
			r.handleAccept(accept)
			r.lock.Unlock()
			break

		case commitS := <-r.commitChan:
			commit := commitS.(*Commit)
			r.lock.Lock()
			r.handleCommit(commit)
			r.lock.Unlock()
			break

		case prepareReplyS := <-r.prepareReplyChan:
			prepareReply := prepareReplyS.(*PrepareReply)
			r.lock.Lock()
			r.handlePrepareReply(prepareReply)
			r.lock.Unlock()
			break

		case preAcceptReplyS := <-r.preAcceptReplyChan:
			preAcceptReply := preAcceptReplyS.(*PreAcceptReply)
			r.lock.Lock()
			r.handlePreAcceptReply(preAcceptReply)
			r.lock.Unlock()
			break

		case acceptReplyS := <-r.acceptReplyChan:
			acceptReply := acceptReplyS.(*AcceptReply)
			r.lock.Lock()
			r.handleAcceptReply(acceptReply)
			r.lock.Unlock()
			break

		case validateS := <-r.validateChan:
			validate := validateS.(*Validate)
			r.lock.Lock()
			r.handleValidate(validate)
			r.lock.Unlock()
			break

		case validateOKS := <-r.validateOKChan:
			validateOK := validateOKS.(*ValidateOK)
			r.lock.Lock()
			r.handleValidateOK(validateOK)
			r.lock.Unlock()
			break

		case waitingS := <-r.waitingChan:
			waiting := waitingS.(*Waiting)
			r.lock.Lock()
			r.handleWaiting(waiting)
			r.lock.Unlock()
			break

		case beacon := <-r.BeaconChan:
			r.ReplyBeacon(beacon)
			break

		case <-r.slowClockChan:
			if r.Beacon {
				r.Printf("weird %d; conflicted %d; slow %d; fast %d\n", r.Stats.M["weird"], r.Stats.M["conflicted"], r.Stats.M["slow"], r.Stats.M["fast"])
				for q := int32(0); q < int32(r.N); q++ {
					if q == r.Id {
						continue
					}
					r.SendBeacon(q)
				}
			}
			break

		case iid := <-r.instancesToRecover:
			r.lock.Lock()
			r.startRecoveryForInstance(iid.replica, iid.instance)
			r.lock.Unlock()
		}
	}
}

func (r *Replica) executeCommands() {
	// 1e6 written as an integer constant (the same value): goose translates the untyped float
	// constant 1e6 as its float64 bits and time.Sleep's argument as a conversion from an untyped
	// float to time.Duration, which Perennial's semantics does not define (only to float types).
	const SLEEP_TIME_NS = 1000000
	problemInstance := make([]int32, r.N)
	timeout := make([]uint64, r.N)
	for q := 0; q < r.N; q++ {
		problemInstance[q] = -1
		timeout[q] = 0
	}

	for !r.Shutdown {
		executed := false
		var toRecover []*instanceId
		r.lock.Lock()
		for q := int32(0); q < int32(r.N); q++ {
			for inst := r.ExecedUpTo[q] + 1; inst <= r.crtInstance[q]; inst++ {
				if r.InstanceSpace[q][inst] != nil && r.InstanceSpace[q][inst].Status == EXECUTED {
					if inst == r.ExecedUpTo[q]+1 {
						r.ExecedUpTo[q] = inst
					}
					continue
				}
				if r.InstanceSpace[q][inst] == nil || r.InstanceSpace[q][inst].Status < COMMITTED || r.InstanceSpace[q][inst].Cmds == nil {
					if inst == problemInstance[q] {
						timeout[q] += SLEEP_TIME_NS
						if timeout[q] >= COMMIT_GRACE_PERIOD {
							for k := problemInstance[q]; k <= r.crtInstance[q]; k++ {
								toRecover = append(toRecover, &instanceId{q, k})
							}
							timeout[q] = 0
						}
					} else {
						problemInstance[q] = inst
						timeout[q] = 0
					}
					break
				}
				if ok := r.exec.executeCommand(int32(q), inst); ok {
					executed = true
					if inst == r.ExecedUpTo[q]+1 {
						r.ExecedUpTo[q] = inst
					}
				}
				// release the lock between the roots of a scan, so that the run loop may
				// take it: no search state spans the release (findSCC leaves every
				// unexecuted instance's Index at 0)
				r.lock.Unlock()
				r.lock.Lock()
			}
		}
		r.lock.Unlock()
		// the run loop takes r.lock to handle each request: send them unlocked
		for _, iid := range toRecover {
			r.instancesToRecover <- iid
		}
		if !executed {
			r.M.Lock()
			r.M.Unlock() // FIXME for cache coherence
			time.Sleep(SLEEP_TIME_NS)
		}
	}
}

func isInitialBallot(ballot int32, replica int32, instance int32) bool {
	return ballot == replica
}

// nextBallot is the ballot of a new explicit prepare of inst after lastTried: a ballot owned by
// r (ballot mod N = r.Id), above every ballot r has seen or tried for the instance (inst.bal,
// lastTried), hence never an initial ballot (those are below N); ok is false if it does not fit
// an int32.
func (r *Replica) nextBallot(inst *Instance, lastTried int32) (int32, bool) {
	b := int64(inst.bal)
	if int64(lastTried) > b {
		b = int64(lastTried)
	}
	if b < 0 {
		b = 0
	}
	n := (b/int64(r.N)+1)*int64(r.N) + int64(r.Id)
	if r.IsLeader {
		for n < int64(r.maxRecvBallot) {
			n += int64(r.N)
		}
	}
	if n > maxBallot {
		return 0, false
	}
	return int32(n), true
}

// makeBallot sets lb.lastTriedBallot to nextBallot (unchanged if there is none).
func (r *Replica) makeBallot(replica int32, instance int32) {
	inst := r.InstanceSpace[replica][instance]
	lb := inst.lb
	if n, ok := r.nextBallot(inst, lb.lastTriedBallot); ok {
		lb.lastTriedBallot = n
	}
}

func (r *Replica) replyPrepare(replicaId int32, reply *PrepareReply) {
	r.SendMsg(replicaId, r.prepareReplyRPC, reply)
}

func (r *Replica) replyPreAccept(replicaId int32, reply *PreAcceptReply) {
	r.SendMsg(replicaId, r.preAcceptReplyRPC, reply)
}

func (r *Replica) replyAccept(replicaId int32, reply *AcceptReply) {
	r.SendMsg(replicaId, r.acceptReplyRPC, reply)
}

func (r *Replica) bcastPrepare(replica int32, instance int32) {
	defer func() {
		if err := recover(); err != nil {
			r.Println("Prepare bcast failed:", err)
		}
	}()
	lb := r.InstanceSpace[replica][instance].lb
	args := &Prepare{r.Id, replica, instance, lb.lastTriedBallot}

	n := r.N - 1
	q := r.Id
	for sent := 0; sent < n; {
		q = (q + 1) % int32(r.N)
		if q == r.Id {
			break
		}
		if !r.alive(q) {
			continue
		}
		r.SendMsg(q, r.prepareRPC, args)
		sent++
	}

}

func (r *Replica) bcastPreAccept(replica int32, instance int32) {
	defer func() {
		if err := recover(); err != nil {
			r.Println("PreAccept bcast failed:", err)
		}
	}()
	inst := r.InstanceSpace[replica][instance]
	lb := inst.lb
	pa := new(PreAccept)
	pa.LeaderId = r.Id
	pa.Replica = replica
	pa.Instance = instance
	pa.Ballot = lb.lastTriedBallot
	pa.Command = lb.cmds
	pa.Seq = inst.initSeq
	pa.Deps = inst.initDeps

	n := r.N - 1
	if r.Thrifty {
		n = r.fastQuorumReplies()
	}

	sent := 0
	for q := 0; q < r.N-1; q++ {
		if !r.alive(r.PreferredPeerOrder[q]) {
			continue
		}
		r.SendMsg(r.PreferredPeerOrder[q], r.preAcceptRPC, pa)
		sent++
		lb.preAcceptsSent = sent
		if sent >= n {
			break
		}
	}
}

// fastFailuresFor is EPaxos*'s e for n replicas, f failures and a requested fast quorum size
// fastQuorum (Ryabinin, Gotsman, Sutra, OPODIS'25, arXiv 2511.02743, Sec. 2 and 4, Theorem 14):
// the fast quorum is n - e, valid when 0 <= e <= f and n >= max(2e+f-1, 2f+1). It is
// n - fastQuorum if that is valid, otherwise 1: the basic fast quorum of 2F replicas (the leader
// included) for n = 2F+1, for which the simplified recovery (explicit prepare's sub-case 3) is
// sound (EPaxos, SOSP'13, Sec. 4.4 and the tech report: the optimized quorum F + floor((F+1)/2)
// needs the full recovery with TryPreAccept; fix_fq_test.go).
func fastFailuresFor(n int, f int, fastQuorum int) int {
	if fastQuorum > 0 {
		e := n - fastQuorum
		if e >= 0 && e <= f && n >= 2*e+f-1 {
			return e
		}
	}
	return 1
}

// configureQuorums sets f (at most floor((n-1)/2), at least 0) and e (fastFailuresFor).
func (r *Replica) configureQuorums(failures int, fastQuorum int) {
	f := failures
	if f > (r.N-1)/2 {
		f = (r.N - 1) / 2
	}
	if f < 0 {
		f = 0
	}
	r.quorumF = f
	r.fastE = fastFailuresFor(r.N, f, fastQuorum)
}

// slowQuorum is EPaxos*'s quorum size n - f: PreAcceptOKs before the slow path, AcceptOKs,
// RecoverOKs (Fig. 3 lines 13 and 10, Fig. 5 line 9).
func (r *Replica) slowQuorum() int {
	return r.N - r.quorumF
}

// slowQuorumReplies is slowQuorum less the coordinator's own vote.
func (r *Replica) slowQuorumReplies() int {
	return r.slowQuorum() - 1
}

// fastFailures is EPaxos*'s e: the fast quorum is n - e replicas (Fig. 3 line 15).
func (r *Replica) fastFailures() int {
	return r.fastE
}

// fastQuorumReplies is the number of PreAcceptOKs equal to the initial dependencies the fast path
// needs besides the coordinator's own: n - e - 1.
func (r *Replica) fastQuorumReplies() int {
	return r.N - r.fastFailures() - 1
}

func (r *Replica) bcastAccept(replica int32, instance int32) {
	defer func() {
		if err := recover(); err != nil {
			r.Println("Accept bcast failed:", err)
		}
	}()

	lb := r.InstanceSpace[replica][instance].lb
	ea := new(Accept)
	ea.LeaderId = r.Id
	ea.Replica = replica
	ea.Instance = instance
	ea.Ballot = lb.lastTriedBallot
	ea.Command = lb.cmds
	ea.Seq = lb.seq
	ea.Deps = lb.deps

	n := r.N - 1
	if r.Thrifty {
		n = r.slowQuorumReplies()
	}

	sent := 0
	for q := 0; q < r.N-1; q++ {
		if !r.alive(r.PreferredPeerOrder[q]) {
			continue
		}
		r.SendMsg(r.PreferredPeerOrder[q], r.acceptRPC, ea)
		sent++
		if sent >= n {
			break
		}
	}
}

func (r *Replica) bcastCommit(replica int32, instance int32) {
	defer func() {
		if err := recover(); err != nil {
			r.Println("Commit bcast failed:", err)
		}
	}()
	lb := r.InstanceSpace[replica][instance].lb
	ec := new(Commit)
	ec.LeaderId = r.Id
	ec.Replica = replica
	ec.Instance = instance
	ec.Command = lb.cmds
	ec.Seq = lb.seq
	ec.Deps = lb.deps
	ec.Ballot = lb.ballot

	for q := 0; q < r.N-1; q++ {
		if !r.alive(r.PreferredPeerOrder[q]) {
			continue
		}
		r.SendMsg(r.PreferredPeerOrder[q], r.commitRPC, ec)
	}
}

func (r *Replica) clearHashtables() {
	for q := 0; q < r.N; q++ {
		r.conflicts[q] = make(map[state.Key]*InstPair, HT_INIT_SIZE)
	}
}

func (r *Replica) updateCommitted(replica int32) {
	r.M.Lock()
	for r.InstanceSpace[replica][r.CommittedUpTo[replica]+1] != nil &&
		(r.InstanceSpace[replica][r.CommittedUpTo[replica]+1].Status == COMMITTED ||
			r.InstanceSpace[replica][r.CommittedUpTo[replica]+1].Status == EXECUTED) {
		r.CommittedUpTo[replica] = r.CommittedUpTo[replica] + 1
	}
	r.M.Unlock()
}

func (r *Replica) updateConflicts(cmds []state.Command, replica int32, instance int32, seq int32) {
	for i := 0; i < len(cmds); i++ {
		if dpair, present := r.conflicts[replica][cmds[i].K]; present {
			if dpair.last < instance {
				r.conflicts[replica][cmds[i].K].last = instance
			}
			if dpair.lastWrite < instance && cmds[i].Op != state.GET {
				r.conflicts[replica][cmds[i].K].lastWrite = instance
			}
		} else {
			r.conflicts[replica][cmds[i].K] = &InstPair{
				last:      instance,
				lastWrite: -1,
			}
			if cmds[i].Op != state.GET {
				r.conflicts[replica][cmds[i].K].lastWrite = instance
			}
		}
		if cmds[i].Op == state.SCAN && r.lastScan[replica] < instance {
			r.lastScan[replica] = instance
		}
		if cmds[i].Op == state.PUT && r.lastPut[replica] < instance {
			r.lastPut[replica] = instance
		}
		if s, present := r.maxSeqPerKey[cmds[i].K]; present {
			if s < seq {
				r.maxSeqPerKey[cmds[i].K] = seq
			}
		} else {
			r.maxSeqPerKey[cmds[i].K] = seq
		}
	}
}

// updateAttributes raises seq and deps over every instance interfering with cmds that r knows,
// in every row, the instance's own leader's row included (the deps may then include
// replica.instance itself or later instances of its row: harmless for execution, they only
// enlarge strongly connected components).
func (r *Replica) updateAttributes(cmds []state.Command, seq int32, deps []int32, replica int32, instance int32) (int32, []int32, bool) {
	changed := false
	for q := 0; q < r.N; q++ {
		for i := 0; i < len(cmds); i++ {
			if dpair, present := (r.conflicts[q])[cmds[i].K]; present {
				d := dpair.lastWrite
				if cmds[i].Op != state.GET {
					d = dpair.last
				}

				if d > deps[q] {
					deps[q] = d
					if seq <= r.InstanceSpace[q][d].Seq {
						seq = r.InstanceSpace[q][d].Seq + 1
					}
					changed = true
				}
			}
			// fix S1: the range case of state.Conflict (a SCAN and a PUT of a key in its
			// range), over-approximated by the row's last PUT (for a SCAN) or SCAN (for a PUT)
			d := int32(-1)
			if cmds[i].Op == state.SCAN {
				d = r.lastPut[q]
			} else if cmds[i].Op == state.PUT {
				d = r.lastScan[q]
			}
			if d > deps[q] {
				deps[q] = d
				if seq <= r.InstanceSpace[q][d].Seq {
					seq = r.InstanceSpace[q][d].Seq + 1
				}
				changed = true
			}
		}
	}
	for i := 0; i < len(cmds); i++ {
		if s, present := r.maxSeqPerKey[cmds[i].K]; present {
			if seq <= s {
				changed = true
				seq = s + 1
			}
		}
	}

	return seq, deps, changed
}

func (r *Replica) mergeAttributes(seq1 int32, deps1 []int32, seq2 int32, deps2 []int32) (int32, []int32, bool) {
	equal := true
	if seq1 != seq2 {
		equal = false
		if seq2 > seq1 {
			seq1 = seq2
		}
	}
	for q := 0; q < r.N; q++ {
		if deps1[q] != deps2[q] {
			equal = false
			if deps2[q] > deps1[q] {
				deps1[q] = deps2[q]
			}
		}
	}
	return seq1, deps1, equal
}

func equal(deps1 []int32, deps2 []int32) bool {
	for i := 0; i < len(deps1); i++ {
		if deps1[i] != deps2[i] {
			return false
		}
	}
	return true
}

func (r *Replica) handlePropose(propose *defs.GPropose) {
	//TODO!! Handle client retries

	if r.crtInstance[r.Id]+1 >= MAX_INSTANCE-1 {
		// the row is full: no instance past its capacity (its last slot stays nil, where
		// updateCommitted's scan stops); the proposal is dropped, unanswered
		return
	}

	batchSize := len(r.ProposeChan) + 1
	r.M.Lock()
	r.Stats.M["totalBatching"]++
	r.Stats.M["totalBatchingSize"] += batchSize
	r.M.Unlock()

	r.crtInstance[r.Id]++

	cmds := make([]state.Command, batchSize)
	proposals := make([]*defs.GPropose, batchSize)
	cmds[0] = propose.Command
	proposals[0] = propose
	for i := 1; i < batchSize; i++ {
		prop := <-r.ProposeChan
		cmds[i] = prop.Command
		proposals[i] = prop
	}

	r.startPhase1(cmds, r.Id, r.crtInstance[r.Id], r.Id, proposals)

	r.cpcounter += len(cmds)

}

func (r *Replica) startPhase1(cmds []state.Command, replica int32, instance int32, ballot int32, proposals []*defs.GPropose) {
	// init command attributes
	seq := int32(0)
	deps := make([]int32, r.N)
	for q := 0; q < r.N; q++ {
		deps[q] = -1
	}
	seq, deps, _ = r.updateAttributes(cmds, seq, deps, replica, instance)
	comDeps := make([]int32, r.N)
	for i := 0; i < r.N; i++ {
		comDeps[i] = -1
	}

	// Fig. 3 line 3 and, for the coordinator's own vote, lines 6-10: its PreAccept(id, c, D)
	// delivered to itself (dep = D: D holds every conflicting instance it knows)
	inst := r.newInstance(replica, instance, cmds, ballot, ballot, PREACCEPTED, seq, copyDeps(deps))
	inst.initCmds = cmds
	inst.initSeq = seq
	inst.initDeps = copyDeps(deps)
	inst.lb = r.newLeaderBookkeeping(proposals, comDeps, copyDeps(deps), ballot, cmds, PREACCEPTED, seq)
	r.InstanceSpace[replica][instance] = inst

	r.updateConflicts(cmds, replica, instance, seq)

	if seq >= r.maxSeq {
		r.maxSeq = seq
	}

	r.recordInstanceMetadata(r.InstanceSpace[r.Id][instance])
	r.recordCommands(cmds)
	r.sync()

	r.bcastPreAccept(replica, instance)
}

// copyDeps returns a copy of deps (nil for nil): the dependency vectors an instance, its leader
// bookkeeping and the messages hold are never shared, since mergeAttributes and updateAttributes
// update theirs in place.
func copyDeps(deps []int32) []int32 {
	if deps == nil {
		return nil
	}
	c := make([]int32, len(deps))
	for i := 0; i < len(deps); i++ {
		c[i] = deps[i]
	}
	return c
}

// sameDeps: deps1 and deps2 are the same dependency vector.
func sameDeps(deps1 []int32, deps2 []int32) bool {
	if len(deps1) != len(deps2) {
		return false
	}
	return equal(deps1, deps2)
}

// inDeps: instance replica.instance belongs to the dependencies deps (deps[q] = d stands for
// instances q.0 .. q.d, as the executor reads it); nil deps are the empty set.
func inDeps(deps []int32, replica int32, instance int32) bool {
	if deps == nil || int(replica) >= len(deps) {
		return false
	}
	return instance <= deps[replica]
}

// isNop: cmds is the payload Nop (state.NOOP()).
func isNop(cmds []state.Command) bool {
	return len(cmds) == 1 && cmds[0].Op == state.NONE
}

// isPreAccepted: status is the preaccepted phase of EPaxos* (PREACCEPTED or PREACCEPTED_EQ).
func isPreAccepted(status int8) bool {
	return status == PREACCEPTED || status == PREACCEPTED_EQ
}

// abal is EPaxos*'s abal (the last ballot of an Accept or Commit) of a reported vbal: the initial
// ballots (below N, and -1 for none) are all EPaxos*'s ballot 0.
func (r *Replica) abal(vbal int32) int32 {
	if vbal < int32(r.N) {
		return 0
	}
	return vbal
}

// isInitial: ballot is EPaxos*'s ballot 0 (no recovery ballot joined: -1 or an initial ballot).
func (r *Replica) isInitial(ballot int32) bool {
	return ballot < int32(r.N)
}

// handlePreAccept is EPaxos*'s "when received PreAccept(id, c, D)" (Fig. 3 lines 4-11; TLA+
// HandlePreAccept, ApplyPreAccept): pre bal[id] = 0 and phase[id] = initial; it records c as
// cmd and initCmd, D as initDep, and its proposal D plus the conflicting instances it knows as
// dep.
func (r *Replica) handlePreAccept(preAccept *PreAccept) {
	inst := r.InstanceSpace[preAccept.Replica][preAccept.Instance]

	if preAccept.Seq >= r.maxSeq {
		r.maxSeq = preAccept.Seq + 1
	}

	if preAccept.Ballot > r.maxRecvBallot {
		r.maxRecvBallot = preAccept.Ballot
	}

	if preAccept.Instance > r.crtInstance[preAccept.Replica] {
		r.crtInstance[preAccept.Replica] = preAccept.Instance
	}

	if inst == nil {
		inst = r.newInstanceDefault(preAccept.Replica, preAccept.Instance)
		r.InstanceSpace[preAccept.Replica][preAccept.Instance] = inst
	}

	// pre: bal[id] = 0 (only the initial ballot sends PreAccepts) and phase[id] = initial
	if !isInitialBallot(preAccept.Ballot, preAccept.Replica, preAccept.Instance) ||
		!r.isInitial(inst.bal) || inst.Status != NONE {
		return
	}

	initDeps := copyDeps(preAccept.Deps)
	seq, deps, _ := r.updateAttributes(preAccept.Command, preAccept.Seq, copyDeps(preAccept.Deps), preAccept.Replica, preAccept.Instance)
	status := PREACCEPTED
	if seq == preAccept.Seq && sameDeps(deps, initDeps) {
		status = PREACCEPTED_EQ
	}
	inst.Cmds = preAccept.Command
	inst.initCmds = preAccept.Command
	inst.initSeq = preAccept.Seq
	inst.initDeps = initDeps
	inst.Seq = seq
	inst.Deps = deps
	inst.bal = preAccept.Ballot
	inst.vbal = preAccept.Ballot
	inst.Status = status

	r.updateConflicts(preAccept.Command, preAccept.Replica, preAccept.Instance, preAccept.Seq)
	r.recordInstanceMetadata(r.InstanceSpace[preAccept.Replica][preAccept.Instance])
	r.recordCommands(preAccept.Command)
	r.sync()

	reply := &PreAcceptReply{
		preAccept.Replica,
		preAccept.Instance,
		inst.bal,
		inst.vbal,
		inst.Seq,
		inst.Deps,
		r.CommittedUpTo,
		inst.Status}
	r.replyPreAccept(preAccept.LeaderId, reply)
}

// handlePreAcceptReply is EPaxos*'s "when received PreAcceptOK(id, D_q) from all q in Q" (Fig. 3
// lines 12-18; TLA+ HandlePreAcceptOK): pre bal[id] = 0, phase[id] = preaccepted and |Q| >= n-f
// (the leader's own vote, its initial dependencies, included). Fast path: n-e votes, every one
// equal to the initial dependencies (the paper's line 15; the TLA+ spec's largestFastQuorum also
// takes n-e equal votes among more that differ), committed with them. Slow path: the union of
// the votes, through Accept, once a quorum has voted and either a vote differs or every
// PreAccept sent has been answered.
func (r *Replica) handlePreAcceptReply(pareply *PreAcceptReply) {
	inst := r.InstanceSpace[pareply.Replica][pareply.Instance]
	if inst == nil || inst.lb == nil {
		return
	}
	lb := inst.lb

	if pareply.Ballot > r.maxRecvBallot {
		r.maxRecvBallot = pareply.Ballot
	}

	if inst.Status >= COMMITTED {
		// committed (maybe executed) here: final
		return
	}

	if !isInitialBallot(lb.lastTriedBallot, pareply.Replica, pareply.Instance) {
		// not the instance's initial coordinator (a recovery bookkeeping)
		return
	}

	if inst.bal != lb.lastTriedBallot || !isPreAccepted(inst.Status) {
		// bal[id] != 0: joined a recovery ballot, which disables the fast path
		return
	}

	if pareply.Ballot != lb.lastTriedBallot {
		return
	}

	if lb.status != PREACCEPTED && lb.status != PREACCEPTED_EQ {
		return
	}

	inst.lb.preAcceptOKs++

	if pareply.Seq != inst.initSeq || !sameDeps(pareply.Deps, inst.initDeps) {
		lb.allEqual = false
		r.M.Lock()
		r.Stats.M["conflicted"]++
		r.M.Unlock()
	}

	seq, deps, _ := r.mergeAttributes(lb.seq, lb.deps, pareply.Seq, pareply.Deps)
	lb.seq = seq
	lb.deps = deps

	allCommitted := true
	if r.N > 7 {
		for q := 0; q < r.N; q++ {
			if inst.lb.committedDeps[q] < pareply.CommittedDeps[q] {
				inst.lb.committedDeps[q] = pareply.CommittedDeps[q]
			}
			if inst.lb.committedDeps[q] < r.CommittedUpTo[q] {
				inst.lb.committedDeps[q] = r.CommittedUpTo[q]
			}
			if inst.lb.committedDeps[q] < inst.Deps[q] {
				allCommitted = false
			}
		}
	}

	// the fast path is still possible while every vote equals the initial dependencies and the
	// PreAccepts not answered yet can make n-e votes
	fastPossible := lb.allEqual && allCommitted && lb.preAcceptsSent >= r.fastQuorumReplies()

	if lb.allEqual && allCommitted && lb.preAcceptOKs >= r.fastQuorumReplies() {
		// Fig. 3 line 16: Commit(0, id, cmd[id], D), D = the initial dependencies
		lb.status = COMMITTED
		lb.ballot = lb.lastTriedBallot
		lb.seq = inst.initSeq
		lb.deps = copyDeps(inst.initDeps)

		inst.Status = COMMITTED
		inst.vbal = lb.lastTriedBallot
		inst.Cmds = lb.cmds
		inst.Deps = copyDeps(lb.deps)
		inst.Seq = lb.seq
		r.recordInstanceMetadata(inst)
		r.sync()

		r.committedHere(inst, pareply.Replica, pareply.Instance)
		r.checkWaiting()
		if inst.lb.clientProposals != nil && !r.Dreply {
			for i := 0; i < len(inst.lb.clientProposals); i++ {
				r.ReplyProposeTS(
					&defs.ProposeReplyTS{
						OK:        TRUE,
						CommandId: inst.lb.clientProposals[i].CommandId,
						Value:     state.NIL(),
						Timestamp: inst.lb.clientProposals[i].Timestamp},
					inst.lb.clientProposals[i].Reply,
					inst.lb.clientProposals[i].Mutex)
			}
		}

		r.bcastCommit(pareply.Replica, pareply.Instance)

		r.M.Lock()
		r.Stats.M["fast"]++
		if inst.proposeTime != 0 {
			r.Stats.M["totalCommitTime"] += int(time.Now().UnixNano() - inst.proposeTime)
		}
		r.M.Unlock()
	} else if inst.lb.preAcceptOKs >= r.slowQuorumReplies() &&
		(!fastPossible || inst.lb.preAcceptOKs >= inst.lb.preAcceptsSent) {
		// Fig. 3 line 18: Accept(0, id, cmd[id], D), D = the union of the votes
		lb.status = ACCEPTED
		lb.ballot = lb.lastTriedBallot
		lb.acceptOKs = 0

		inst.Status = ACCEPTED
		inst.vbal = lb.lastTriedBallot
		inst.Cmds = lb.cmds
		inst.Deps = copyDeps(lb.deps)
		inst.Seq = lb.seq
		r.recordInstanceMetadata(inst)
		r.sync()

		r.bcastAccept(pareply.Replica, pareply.Instance)

		r.M.Lock()
		r.Stats.M["slow"]++
		if !allCommitted {
			r.Stats.M["weird"]++
		}
		r.M.Unlock()
	}
}

// handleAccept is EPaxos*'s "when received Accept(b, id, c, D)" (Fig. 3, Accept lines 1-8; TLA+
// HandleAccept, ApplyAccept): pre bal[id] <= b; a committed instance is final here (it keeps its
// value, which Agreement makes the accepted one, and answers with its ballot).
func (r *Replica) handleAccept(accept *Accept) {
	inst := r.InstanceSpace[accept.Replica][accept.Instance]

	if accept.Ballot > r.maxRecvBallot {
		r.maxRecvBallot = accept.Ballot
	}

	if accept.Instance > r.crtInstance[accept.Replica] {
		r.crtInstance[accept.Replica] = accept.Instance
	}

	if inst == nil {
		inst = r.newInstanceDefault(accept.Replica, accept.Instance)
		r.InstanceSpace[accept.Replica][accept.Instance] = inst
	}

	if accept.Ballot < inst.bal {
		r.Printf("Smaller ballot %d < %d\n", accept.Ballot, inst.bal)
		// rejected: no reply (as handlePreAccept); a reply would carry inst.bal, which the
		// proposer of that ballot would count as an acceptance of its own Accept
		return
	} else if inst.Status >= COMMITTED {
		r.Printf("Already committed / executed \n")
	} else {
		inst.Cmds = accept.Command
		inst.Deps = accept.Deps
		inst.Seq = accept.Seq
		inst.bal = accept.Ballot
		inst.vbal = accept.Ballot
		inst.Status = ACCEPTED
		// cmd[id] <- c: later PreAccepts of conflicting commands depend on id
		r.updateConflicts(accept.Command, accept.Replica, accept.Instance, accept.Seq)
		r.recordInstanceMetadata(r.InstanceSpace[accept.Replica][accept.Instance])
		r.recordCommands(accept.Command)
		r.sync()
	}

	reply := &AcceptReply{accept.Replica, accept.Instance, inst.bal}
	r.replyAccept(accept.LeaderId, reply)

}

// handleAcceptReply is EPaxos*'s "when received AcceptOK(b, id) from Q" (Fig. 3, Accept lines
// 9-11; TLA+ HandleAcceptOK): pre bal[id] = b, phase[id] = accepted and |Q| >= n-f (the
// coordinator's own vote included).
func (r *Replica) handleAcceptReply(areply *AcceptReply) {
	inst := r.InstanceSpace[areply.Replica][areply.Instance]
	if inst == nil || inst.lb == nil {
		return
	}
	lb := inst.lb

	if areply.Ballot > r.maxRecvBallot {
		r.maxRecvBallot = areply.Ballot
	}

	if lb.status != ACCEPTED || inst.Status >= COMMITTED {
		// not accepting, or committed (maybe executed) here: final
		return
	}

	if inst.bal > lb.lastTriedBallot {
		// promised a higher ballot: no longer the leader of this one
		return
	}

	if lb.lastTriedBallot != areply.Ballot {
		return
	}

	inst.lb.acceptOKs++

	if inst.lb.acceptOKs+1 >= r.slowQuorum() {
		lb.status = COMMITTED
		inst.Status = COMMITTED
		r.recordInstanceMetadata(inst)
		r.sync()
		r.committedHere(inst, areply.Replica, areply.Instance)

		if inst.lb.clientProposals != nil && !r.Dreply {
			for i := 0; i < len(inst.lb.clientProposals); i++ {
				r.ReplyProposeTS(
					&defs.ProposeReplyTS{
						OK:        TRUE,
						CommandId: inst.lb.clientProposals[i].CommandId,
						Value:     state.NIL(),
						Timestamp: inst.lb.clientProposals[i].Timestamp},
					inst.lb.clientProposals[i].Reply,
					inst.lb.clientProposals[i].Mutex)
			}
		}

		r.bcastCommit(areply.Replica, areply.Instance)
		r.M.Lock()
		if inst.proposeTime != 0 {
			r.Stats.M["totalCommitTime"] += int(time.Now().UnixNano() - inst.proposeTime)
		}
		r.M.Unlock()
		r.checkWaiting()
	}
}

// handleCommit is EPaxos*'s "when received Commit(b, id, c, D)" (Fig. 3, Commit lines 12-17;
// TLA+ HandleCommit, ApplyCommit), with bal[id] <= b for its pre (a Commit carries the decided
// value at any ballot, Invariant 1); a committed instance is final here.
func (r *Replica) handleCommit(commit *Commit) {
	inst := r.InstanceSpace[commit.Replica][commit.Instance]

	if commit.Instance > r.crtInstance[commit.Replica] {
		r.crtInstance[commit.Replica] = commit.Instance
	}

	if commit.Ballot > r.maxRecvBallot {
		r.maxRecvBallot = commit.Ballot
	}

	if inst == nil {
		r.InstanceSpace[commit.Replica][commit.Instance] = r.newInstanceDefault(commit.Replica, commit.Instance)
		inst = r.InstanceSpace[commit.Replica][commit.Instance]
	}

	if inst.Status >= COMMITTED {
		return
	}

	if commit.Ballot < inst.bal {
		return
	}

	inst.bal = commit.Ballot
	inst.vbal = commit.Ballot
	inst.Cmds = commit.Command
	inst.Seq = commit.Seq
	inst.Deps = commit.Deps
	inst.Status = COMMITTED

	r.updateConflicts(commit.Command, commit.Replica, commit.Instance, commit.Seq)
	r.committedHere(inst, commit.Replica, commit.Instance)
	r.recordInstanceMetadata(r.InstanceSpace[commit.Replica][commit.Instance])
	r.recordCommands(commit.Command)
	r.checkWaiting()
}

// committedHere is what follows an instance's commit at this replica, whatever the path: the
// committed prefix of its row, and, at the instance's initial coordinator, the resubmission of
// its client proposals if the instance was committed as a Nop (EPaxos*, Fig. 8 lines 4-5).
func (r *Replica) committedHere(inst *Instance, replica int32, instance int32) {
	r.updateCommitted(replica)
	if replica == r.Id && isNop(inst.Cmds) && inst.lb != nil && inst.lb.clientProposals != nil {
		for _, p := range inst.lb.clientProposals {
			r.Printf("In %d.%d, re-proposing %s \n", replica, instance, p.Command.String())
			r.ProposeChan <- p
		}
		inst.lb.clientProposals = nil
	}
}

/**********************************************************************

                     RECOVERY ACTIONS (EPaxos*, Fig. 5)

***********************************************************************/

func (r *Replica) BeTheLeader(args *defs.BeTheLeaderArgs, reply *defs.BeTheLeaderReply) error {
	r.lock.Lock()
	r.IsLeader = true
	r.lock.Unlock()
	r.Println("I am the leader")
	return nil
}

// recoverOK is this replica's RecoverOK(b, id, abal, cmd, dep, initDep, phase) for inst (Fig. 5
// line 7; TLA+ RecoverOKMsg): VBallot is the abal (initial ballots standing for 0).
func (r *Replica) recoverOK(inst *Instance, replica int32, instance int32) *PrepareReply {
	return &PrepareReply{
		r.Id,
		replica,
		instance,
		inst.bal,
		inst.vbal,
		inst.Status,
		inst.Cmds,
		inst.Seq,
		inst.Deps,
		inst.initSeq,
		inst.initDeps}
}

// startRecoveryForInstance is EPaxos*'s recover(id) (Fig. 5 lines 1-3; TLA+ StartRecover): a
// ballot b owned by this replica above bal[id], Recover(b, id) to all, its own RecoverOK
// delivered at once.
func (r *Replica) startRecoveryForInstance(replica int32, instance int32) {
	inst := r.InstanceSpace[replica][instance]
	if inst == nil {
		inst = r.newInstanceDefault(replica, instance)
		r.InstanceSpace[replica][instance] = inst
	} else if inst.Status >= COMMITTED && inst.Cmds != nil {
		r.Printf("No need to recover %d.%d", replica, instance)
		return
	}

	if _, ok := r.nextBallot(inst, 0); !ok {
		// no ballot left above the ones seen: the instance stays as it is
		return
	}

	var proposals []*defs.GPropose = nil
	if inst.lb != nil {
		proposals = inst.lb.clientProposals
	}
	inst.lb = r.newLeaderBookkeepingDefault()
	lb := inst.lb
	lb.clientProposals = proposals
	r.makeBallot(replica, instance)

	// the coordinator joins its ballot (Recover's pre, bal[id] < b, holds) and answers itself
	inst.bal = lb.lastTriedBallot
	lb.prepareReplies = append(lb.prepareReplies, r.recoverOK(inst, replica, instance))
	lb.preparing = true

	r.M.Lock()
	r.Stats.M["recoveries"]++
	r.M.Unlock()
	r.bcastPrepare(replica, instance)
}

// handlePrepare is EPaxos*'s "when received Recover(b, id)" (Fig. 5 lines 4-7; TLA+
// HandleRecover, ApplyRecover): pre bal[id] < b; it joins b and answers RecoverOK.
func (r *Replica) handlePrepare(prepare *Prepare) {
	inst := r.InstanceSpace[prepare.Replica][prepare.Instance]

	if prepare.Ballot > r.maxRecvBallot {
		r.maxRecvBallot = prepare.Ballot
	}

	if inst == nil {
		r.InstanceSpace[prepare.Replica][prepare.Instance] = r.newInstanceDefault(prepare.Replica, prepare.Instance)
		inst = r.InstanceSpace[prepare.Replica][prepare.Instance]
	}

	if prepare.Ballot <= inst.bal {
		r.Printf("Joined higher ballot %d <= %d", prepare.Ballot, inst.bal)
		return
	}
	inst.bal = prepare.Ballot

	r.replyPrepare(prepare.LeaderId, r.recoverOK(inst, prepare.Replica, prepare.Instance))
}

// recoveryLB returns the instance's recovery bookkeeping if this replica coordinates a recovery
// of it at ballot b that it may continue (it has promised no higher ballot, the instance is not
// committed here), or nil.
func (r *Replica) recoveryLB(replica int32, instance int32, b int32) *LeaderBookkeeping {
	inst := r.InstanceSpace[replica][instance]
	if inst == nil || inst.lb == nil {
		return nil
	}
	lb := inst.lb
	if lb.lastTriedBallot != b || isInitialBallot(b, replica, instance) {
		return nil
	}
	if inst.bal > lb.lastTriedBallot || inst.Status >= COMMITTED {
		// promised a higher ballot, or committed (maybe executed) here: final
		lb.preparing = false
		lb.validating = false
		lb.waiting = false
		return nil
	}
	return lb
}

// handlePrepareReply is EPaxos*'s "when received RecoverOK(b, id, ...) from all q in Q" (Fig. 5
// lines 8-38; TLA+ HandleRecoverOK): Q is the first n-f distinct acceptors to answer. A RecoverOK
// arriving later (from q not in Q) is kept for the wait's line-34 case.
func (r *Replica) handlePrepareReply(preply *PrepareReply) {
	if preply.Ballot > r.maxRecvBallot {
		r.maxRecvBallot = preply.Ballot
	}

	lb := r.recoveryLB(preply.Replica, preply.Instance, preply.Ballot)
	if lb == nil {
		return
	}
	if !lb.preparing && !lb.validating && !lb.waiting {
		return
	}

	// a quorum is a set of distinct acceptors
	for _, e := range lb.prepareReplies {
		if e.AcceptorId == preply.AcceptorId {
			return
		}
	}
	lb.prepareReplies = append(lb.prepareReplies, preply)

	if lb.waiting {
		r.checkWaiting()
		return
	}
	if !lb.preparing || len(lb.prepareReplies) < r.slowQuorum() {
		return
	}
	lb.preparing = false
	lb.qSize = len(lb.prepareReplies)
	r.recoverFromQuorum(preply.Replica, preply.Instance)
	r.checkWaiting()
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

// recoverFromQuorum is Fig. 5 lines 10-18 and 38 over the RecoverOK quorum Q.
func (r *Replica) recoverFromQuorum(replica int32, instance int32) {
	inst := r.InstanceSpace[replica][instance]
	lb := inst.lb

	// line 10: b_max, the highest abal in Q; line 11: U, the replies with abal = b_max
	bmax := int32(0)
	for i := 0; i < lb.qSize; i++ {
		if a := r.abal(lb.prepareReplies[i].VBallot); a > bmax {
			bmax = a
		}
	}
	var committedRep *PrepareReply
	var acceptedRep *PrepareReply
	for i := 0; i < lb.qSize; i++ {
		e := lb.prepareReplies[i]
		if r.abal(e.VBallot) != bmax {
			continue
		}
		if e.Status >= COMMITTED && committedRep == nil {
			committedRep = e
		}
		if e.Status == ACCEPTED && acceptedRep == nil {
			acceptedRep = e
		}
	}

	if committedRep != nil {
		// line 12: Commit(b, id, c_q, dep_q)
		r.recoveryCommit(replica, instance, committedRep.Command, committedRep.Seq, committedRep.Deps)
		return
	}
	if acceptedRep != nil {
		// line 13: Accept(b, id, c_q, dep_q)
		r.recoveryAccept(replica, instance, acceptedRep.Command, acceptedRep.Seq, acceptedRep.Deps)
		return
	}
	if lb.inQuorum(replica) {
		// line 14: the initial coordinator is in Q, so the instance did not take the fast path
		r.recoveryAcceptNop(replica, instance)
		return
	}

	// line 15: R, the replies of Q pre-accepted with their initial dependencies
	var chosen *PrepareReply
	rmax := 0
	for i := 0; i < lb.qSize; i++ {
		e := lb.prepareReplies[i]
		if isPreAccepted(e.Status) && e.Seq == e.InitSeq && sameDeps(e.Deps, e.InitDeps) {
			rmax++
			if chosen == nil {
				chosen = e
			}
		}
	}
	if chosen == nil || rmax < lb.qSize-r.fastFailures() {
		// line 38
		r.recoveryAcceptNop(replica, instance)
		return
	}

	// lines 16-19: |R_max|; Validate(b, id, c, D) to Q, this replica's own ValidateOK at once
	lb.rmax = rmax
	lb.cmds = chosen.Command
	lb.seq = chosen.Seq
	lb.deps = copyDeps(chosen.Deps)
	lb.validating = true
	lb.validateOKs = make([]bool, r.N)
	lb.nValidateOKs = 0
	lb.invReplica = nil
	lb.invInstance = nil
	lb.invStatus = nil

	own := r.validateHere(inst, replica, instance, lb.lastTriedBallot, lb.cmds, lb.seq, lb.deps)
	v := &Validate{r.Id, replica, instance, lb.lastTriedBallot, lb.cmds, lb.seq, lb.deps}
	for i := 0; i < lb.qSize; i++ {
		q := lb.prepareReplies[i].AcceptorId
		if q != r.Id {
			r.SendMsg(q, r.validateRPC, v)
		}
	}
	r.handleValidateOK(own)
}

// validateHere is "when received Validate(b, id, c, D)" at this replica once its pre (bal[id] =
// b) holds (Fig. 5 lines 41-44; TLA+ ApplyValidate, ComputeI): it stores c as cmd and initCmd and
// D as initDep, and returns its ValidateOK(b, id, I).
func (r *Replica) validateHere(inst *Instance, replica int32, instance int32, ballot int32, cmds []state.Command, seq int32, deps []int32) *ValidateOK {
	reply := &ValidateOK{r.Id, replica, instance, ballot, make([]int32, 0), make([]int32, 0), make([]int32, 0)}
	r.invalidating(reply, replica, instance, cmds, deps)

	inst.Cmds = cmds
	inst.initCmds = cmds
	inst.initSeq = seq
	inst.initDeps = copyDeps(deps)
	if instance > r.crtInstance[replica] {
		r.crtInstance[replica] = instance
	}
	// cmd[id] <- c: later PreAccepts of conflicting commands depend on id
	r.updateConflicts(cmds, replica, instance, seq)
	return reply
}

// invalidating adds to reply the set I of Fig. 5 line 44 (TLA+ ComputeI) for the recovery of
// replica.instance with payload cmds and dependencies deps: every other instance id' not in deps
// such that, if id' is committed here, its payload is not a Nop, conflicts with cmds and does not
// depend on the instance, and otherwise its initial payload is known, conflicts with cmds, and
// its initial dependencies do not hold the instance.
func (r *Replica) invalidating(reply *ValidateOK, replica int32, instance int32, cmds []state.Command, deps []int32) {
	for q := int32(0); q < int32(r.N); q++ {
		from := int32(0)
		if int(q) < len(deps) {
			from = deps[q] + 1
		}
		for i := from; i <= r.crtInstance[q]; i++ {
			if q == replica && i == instance {
				continue
			}
			other := r.InstanceSpace[q][i]
			if other == nil {
				continue
			}
			add := false
			if other.Status >= COMMITTED {
				add = other.Cmds != nil && !isNop(other.Cmds) && state.ConflictBatch(other.Cmds, cmds) &&
					!inDeps(other.Deps, replica, instance)
			} else {
				add = other.initCmds != nil && state.ConflictBatch(other.initCmds, cmds) &&
					!inDeps(other.initDeps, replica, instance)
			}
			if add {
				reply.IReplica = append(reply.IReplica, q)
				reply.IInstance = append(reply.IInstance, i)
				reply.IStatus = append(reply.IStatus, int32(other.Status))
			}
		}
	}
}

// handleValidate is EPaxos*'s "when received Validate(b, id, c, D)" (Fig. 5 lines 39-45; TLA+
// HandleValidate): pre bal[id] = b.
func (r *Replica) handleValidate(v *Validate) {
	inst := r.InstanceSpace[v.Replica][v.Instance]

	if v.Ballot > r.maxRecvBallot {
		r.maxRecvBallot = v.Ballot
	}

	if inst == nil {
		inst = r.newInstanceDefault(v.Replica, v.Instance)
		r.InstanceSpace[v.Replica][v.Instance] = inst
	}

	if inst.bal != v.Ballot {
		return
	}

	r.SendMsg(v.LeaderId, r.validateOKRPC, r.validateHere(inst, v.Replica, v.Instance, v.Ballot, v.Command, v.Seq, v.Deps))
}

// handleValidateOK is EPaxos*'s "wait until received ValidateOK(b, id, I_q) from all q in Q"
// and what follows (Fig. 5 lines 19-26; TLA+ HandleValidateOK).
func (r *Replica) handleValidateOK(vok *ValidateOK) {
	if vok.Ballot > r.maxRecvBallot {
		r.maxRecvBallot = vok.Ballot
	}

	lb := r.recoveryLB(vok.Replica, vok.Instance, vok.Ballot)
	if lb == nil || !lb.validating {
		return
	}
	if !lb.inQuorum(vok.AcceptorId) || lb.validateOKs[vok.AcceptorId] {
		return
	}
	lb.validateOKs[vok.AcceptorId] = true
	lb.nValidateOKs++

	// line 20: I, the union of the I_q
	for k := 0; k < len(vok.IReplica) && k < len(vok.IInstance) && k < len(vok.IStatus); k++ {
		lb.addInvalidating(vok.IReplica[k], vok.IInstance[k], vok.IStatus[k])
	}

	if lb.nValidateOKs < lb.qSize {
		return
	}
	lb.validating = false

	if len(lb.invReplica) == 0 {
		// line 22: no invalidating instance
		r.recoveryAccept(vok.Replica, vok.Instance, lb.cmds, lb.seq, lb.deps)
		return
	}
	anyCommitted := false
	coordOutside := false
	for k := 0; k < len(lb.invReplica); k++ {
		if lb.invStatus[k] >= int32(COMMITTED) {
			anyCommitted = true
		}
		if !lb.inQuorum(lb.invReplica[k]) {
			coordOutside = true
		}
	}
	if anyCommitted || (lb.rmax == lb.qSize-r.fastFailures() && coordOutside) {
		// line 24: an invalidating instance, or (Lemma 11) |R_max| = |Q| - e and the initial
		// coordinator of a potentially invalidating instance is not in Q
		r.recoveryAcceptNop(vok.Replica, vok.Instance)
		return
	}

	// lines 26-27: Waiting(id, |R_max|) to all, then wait; this replica receives its own at
	// once (self-addressed messages are delivered immediately: its other recoveries may wait
	// on this instance, line 32)
	lb.waiting = true
	w := &Waiting{vok.Replica, vok.Instance, int32(lb.rmax)}
	if inst := r.InstanceSpace[vok.Replica][vok.Instance]; w.K > inst.waitingK {
		inst.waitingK = w.K
	}
	for q := int32(0); q < int32(r.N); q++ {
		if q != r.Id {
			r.SendMsg(q, r.waitingRPC, w)
		}
	}
	r.waitingRecoveries = append(r.waitingRecoveries, &instanceId{vok.Replica, vok.Instance})
	r.checkWaiting()
}

// addInvalidating adds instance q.i with the reported status to the recovery's set I (once,
// with the highest status reported).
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

// handleWaiting records that Waiting(id', k') was received (Fig. 5 line 32's premise): the
// largest k' received for each instance.
func (r *Replica) handleWaiting(w *Waiting) {
	if w.Replica < 0 || int(w.Replica) >= r.N || w.Instance < 0 || int(w.Instance) >= len(r.InstanceSpace[w.Replica]) {
		return
	}
	inst := r.InstanceSpace[w.Replica][w.Instance]
	if inst == nil {
		inst = r.newInstanceDefault(w.Replica, w.Instance)
		r.InstanceSpace[w.Replica][w.Instance] = inst
	}
	if w.K > inst.waitingK {
		inst.waitingK = w.K
	}
	r.checkWaiting()
}

// checkWaiting re-evaluates the wait of every recovery waiting at line 27 (Fig. 5 lines 27-37;
// TLA+ HandlePostWaiting), until none can proceed.
func (r *Replica) checkWaiting() {
	for progress := true; progress; {
		progress = false
		var still []*instanceId
		for _, iid := range r.waitingRecoveries {
			lb := r.InstanceSpace[iid.replica][iid.instance].lb
			if lb == nil || !lb.waiting {
				progress = true
				continue
			}
			if r.recoveryLB(iid.replica, iid.instance, lb.lastTriedBallot) == nil {
				progress = true
				continue
			}
			if r.endWait(iid.replica, iid.instance) {
				lb.waiting = false
				progress = true
				continue
			}
			still = append(still, iid)
		}
		r.waitingRecoveries = still
	}
}

// endWait decides the wait of the recovery of replica.instance if one of its cases holds, and
// returns whether it did.
func (r *Replica) endWait(replica int32, instance int32) bool {
	lb := r.InstanceSpace[replica][instance].lb

	// line 34: a RecoverOK of ballot b from q not in Q, committed, accepted, or from the
	// initial coordinator
	for j := lb.qSize; j < len(lb.prepareReplies); j++ {
		e := lb.prepareReplies[j]
		if e.Status >= COMMITTED {
			r.recoveryCommit(replica, instance, e.Command, e.Seq, e.Deps)
			return true
		}
		if e.Status == ACCEPTED {
			r.recoveryAccept(replica, instance, e.Command, e.Seq, e.Deps)
			return true
		}
		if e.AcceptorId == replica {
			r.recoveryAcceptNop(replica, instance)
			return true
		}
	}

	allResolved := true
	for k := 0; k < len(lb.invReplica); k++ {
		other := r.InstanceSpace[lb.invReplica[k]][lb.invInstance[k]]
		if other == nil || other.Status < COMMITTED {
			allResolved = false
			continue
		}
		if !isNop(other.Cmds) && !inDeps(other.Deps, replica, instance) {
			// line 28: an instance of I committed here, not a Nop, without the instance in its
			// dependencies
			r.recoveryAcceptNop(replica, instance)
			return true
		}
	}
	if allResolved {
		// line 30: every instance of I committed here, as a Nop or depending on the instance
		r.recoveryAccept(replica, instance, lb.cmds, lb.seq, lb.deps)
		return true
	}
	for k := 0; k < len(lb.invReplica); k++ {
		other := r.InstanceSpace[lb.invReplica[k]][lb.invInstance[k]]
		if other != nil && int(other.waitingK) > r.slowQuorum()-r.fastFailures() {
			// line 32: Waiting(id', k') received for an instance of I, k' > n-f-e (Lemma 12)
			r.recoveryAcceptNop(replica, instance)
			return true
		}
	}
	return false
}

// recoveryAccept is "send Accept(b, id, c, D) to all" of a recovery at ballot b: the coordinator
// accepts at once (its own AcceptOK) and starts Fig. 3's slow path at b.
func (r *Replica) recoveryAccept(replica int32, instance int32, cmds []state.Command, seq int32, deps []int32) {
	inst := r.InstanceSpace[replica][instance]
	lb := inst.lb
	lb.preparing = false
	lb.validating = false
	lb.waiting = false
	lb.cmds = cmds
	lb.seq = seq
	lb.deps = copyDeps(deps)
	lb.status = ACCEPTED
	lb.ballot = lb.lastTriedBallot
	lb.acceptOKs = 0

	inst.Cmds = cmds
	inst.Seq = seq
	inst.Deps = copyDeps(deps)
	inst.bal = lb.lastTriedBallot
	inst.vbal = lb.lastTriedBallot
	inst.Status = ACCEPTED
	if instance > r.crtInstance[replica] {
		r.crtInstance[replica] = instance
	}
	r.updateConflicts(cmds, replica, instance, seq)
	r.recordInstanceMetadata(inst)
	r.recordCommands(cmds)
	r.sync()

	r.bcastAccept(replica, instance)
}

// recoveryAcceptNop is "send Accept(b, id, Nop, {}) to all".
func (r *Replica) recoveryAcceptNop(replica int32, instance int32) {
	r.M.Lock()
	r.Stats.M["nops"]++
	r.M.Unlock()
	r.recoveryAccept(replica, instance, state.NOOP(), 0, r.newNilDeps())
}

// recoveryCommit is "send Commit(b, id, c, D) to all" of a recovery at ballot b: the coordinator
// commits at once.
func (r *Replica) recoveryCommit(replica int32, instance int32, cmds []state.Command, seq int32, deps []int32) {
	inst := r.InstanceSpace[replica][instance]
	lb := inst.lb
	lb.preparing = false
	lb.validating = false
	lb.waiting = false
	lb.cmds = cmds
	lb.seq = seq
	lb.deps = copyDeps(deps)
	lb.status = COMMITTED
	lb.ballot = lb.lastTriedBallot

	inst.Cmds = cmds
	inst.Seq = seq
	inst.Deps = copyDeps(deps)
	inst.bal = lb.lastTriedBallot
	inst.vbal = lb.lastTriedBallot
	inst.Status = COMMITTED
	if instance > r.crtInstance[replica] {
		r.crtInstance[replica] = instance
	}
	r.updateConflicts(cmds, replica, instance, seq)
	r.committedHere(inst, replica, instance)
	r.recordInstanceMetadata(inst)
	r.recordCommands(cmds)
	r.sync()

	r.bcastCommit(replica, instance)
}

func (r *Replica) newInstanceDefault(replica int32, instance int32) *Instance {
	return r.newInstance(replica, instance, nil, -1, -1, NONE, -1, nil)
}

func (r *Replica) newInstance(replica int32, instance int32, cmds []state.Command, cballot int32, lballot int32, status int8, seq int32, deps []int32) *Instance {
	return &Instance{cmds, cballot, lballot, status, seq, deps, nil, 0, 0, nil, time.Now().UnixNano(), &instanceId{replica, instance}, nil, -1, nil, 0}
}

func (r *Replica) newLeaderBookkeepingDefault() *LeaderBookkeeping {
	return r.newLeaderBookkeeping(nil, r.newNilDeps(), r.newNilDeps(), 0, nil, NONE, -1)
}

func (r *Replica) newLeaderBookkeeping(p []*defs.GPropose, committedDeps []int32, deps []int32, lastTriedBallot int32, cmds []state.Command, status int8, seq int32) *LeaderBookkeeping {
	return &LeaderBookkeeping{
		clientProposals: p,
		ballot:          -1,
		allEqual:        true,
		committedDeps:   committedDeps,
		lastTriedBallot: lastTriedBallot,
		cmds:            cmds,
		status:          status,
		seq:             seq,
		deps:            deps,
	}
}

func (r *Replica) newNilDeps() []int32 {
	nildeps := make([]int32, r.N)
	for i := 0; i < r.N; i++ {
		nildeps[i] = -1
	}
	return nildeps
}

// alive reads r.Alive[q], which replicaListener writes under r.M when a peer's connection ends.
func (r *Replica) alive(q int32) bool {
	r.M.Lock()
	defer r.M.Unlock()
	return r.Alive[q]
}
