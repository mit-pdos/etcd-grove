package check

// The fields a report may have, as bits of Event.Has: `"f" \in DOMAIN ev` is ev.Has&F != 0. A
// field present with a value of a kind the binding cannot read there (a string where it reads a
// number, ...) also has its bit in Event.Bad. Reading an absent or bad field is an EvalError, as in
// TLC.
const (
	FE uint32 = 1 << iota
	FNode
	FTerm
	FVoteTerm
	FVoteFor
	FLastIndex
	FLastTerm
	FSnapIndex
	FSnapTerm
	FFirstIndex
	FKey
	FValue
	FFirst
	FEntries
	FFrom
	FTo
	FRole
	FKind
	FPeer
	FSrc
	FReq
	FResp
	FCommit
	FIndex
	FEntry
)

// Scalar is a report's `value` (stable.set): a number (CurrentTerm, LastVoteTerm) or a string
// (LastVoteCand).
type Scalar struct {
	IsStr bool
	Str   string
	Int   int
}

// int is the value read as a number: comparing a string with a number is an EvalError in TLC.
func (v Scalar) int() int {
	if v.IsStr {
		evalError("a string compared with a number (stable.set's value)")
	}
	return v.Int
}

// str is the value read as a server name.
func (v Scalar) str() string {
	if !v.IsStr {
		evalError("a number compared with a string (stable.set's value)")
	}
	return v.Str
}

// The fields of a reported request, as bits of Req.Has (and Req.Bad).
const (
	QTerm uint32 = 1 << iota
	QLastLogIndex
	QLastLogTerm
	QPrevLogIndex
	QPrevLogTerm
	QEntries
	QCommit
	QIndex
	QLastTerm
)

// Req is a report's `req`: a vote or pre-vote request `{term, lastLogIndex, lastLogTerm}`, an
// append or heartbeat `{term, prevLogIndex, prevLogTerm, entries, commit}`, a snapshot `{term,
// index, lastTerm}`, a timeout-now `{}`. Fields the binding never reads (`transfer`) are dropped.
type Req struct {
	Has          uint32
	Bad          uint32
	Term         int
	LastLogIndex int
	LastLogTerm  int
	PrevLogIndex int
	PrevLogTerm  int
	Entries      []Entry
	Commit       int
	Index        int
	LastTerm     int
}

func (r *Req) need(f uint32) {
	if r.Has&f == 0 {
		evalError("a field the request does not have")
	}
	if r.Bad&f != 0 {
		evalError("a field of the request of the wrong kind")
	}
}

func (r *Req) term() int {
	r.need(QTerm)
	return r.Term
}

func (r *Req) lastLogIndex() int {
	r.need(QLastLogIndex)
	return r.LastLogIndex
}

func (r *Req) lastLogTerm() int {
	r.need(QLastLogTerm)
	return r.LastLogTerm
}

func (r *Req) prevLogIndex() int {
	r.need(QPrevLogIndex)
	return r.PrevLogIndex
}

func (r *Req) prevLogTerm() int {
	r.need(QPrevLogTerm)
	return r.PrevLogTerm
}

func (r *Req) entries() []Entry {
	r.need(QEntries)
	return r.Entries
}

func (r *Req) commit() int {
	r.need(QCommit)
	return r.Commit
}

func (r *Req) index() int {
	r.need(QIndex)
	return r.Index
}

func (r *Req) lastTerm() int {
	r.need(QLastTerm)
	return r.LastTerm
}

// The fields of a reported response, as bits of Resp.Has (and Resp.Bad).
const (
	RGranted uint32 = 1 << iota
	RSuccess
	RTerm
)

// Resp is a report's `resp`: `{term, granted}` or `{term, success, lastLog}` (`lastLog` dropped).
type Resp struct {
	Has     uint32
	Bad     uint32
	Granted bool
	Success bool
	Term    int
}

func (r *Resp) need(f uint32) {
	if r.Has&f == 0 {
		evalError("a field the response does not have")
	}
	if r.Bad&f != 0 {
		evalError("a field of the response of the wrong kind")
	}
}

func (r *Resp) granted() bool {
	r.need(RGranted)
	return r.Granted
}

func (r *Resp) success() bool {
	r.need(RSuccess)
	return r.Success
}

func (r *Resp) term() int {
	r.need(RTerm)
	return r.Term
}

// Event is one report of the stream: TraceKit's StreamEvent(i) (antithesis-fm/tracekit/stream/
// TraceKit.java turns a JSON line into a TLA+ record). Fields the binding never reads (`k`, `seq`,
// `boot`, `applied`, ...) are dropped. `term` is the boot report's term and the snapshot's last
// term (snap.store); `index` the applied or snapshot index; `commit` the node's commit index;
// `from`/`to` the range of log.delete.
type Event struct {
	Has        uint32
	Bad        uint32
	E          string
	Node       string
	Term       int
	VoteTerm   int
	VoteFor    string
	LastIndex  int
	LastTerm   int
	SnapIndex  int
	SnapTerm   int
	FirstIndex int
	Key        string
	Value      Scalar
	First      int
	Entries    []Entry
	From       int
	To         int
	Role       string
	Kind       string
	Peer       string
	Src        string
	Req        Req
	Resp       Resp
	Commit     int
	Index      int
	Entry      Entry
}

// has is `Has(ev, f)` (TK 49): the field is in the record (whatever its value).
func (ev *Event) has(f uint32) bool { return ev.Has&f != 0 }

func (ev *Event) need(f uint32) {
	if ev.Has&f == 0 {
		evalError("a field the report does not have")
	}
	if ev.Bad&f != 0 {
		evalError("a field of the report of the wrong kind")
	}
}

func (ev *Event) e() string {
	ev.need(FE)
	return ev.E
}

func (ev *Event) node() string {
	ev.need(FNode)
	return ev.Node
}

func (ev *Event) term() int {
	ev.need(FTerm)
	return ev.Term
}

func (ev *Event) voteTerm() int {
	ev.need(FVoteTerm)
	return ev.VoteTerm
}

func (ev *Event) voteFor() string {
	ev.need(FVoteFor)
	return ev.VoteFor
}

func (ev *Event) lastIndex() int {
	ev.need(FLastIndex)
	return ev.LastIndex
}

func (ev *Event) lastTerm() int {
	ev.need(FLastTerm)
	return ev.LastTerm
}

func (ev *Event) snapIndex() int {
	ev.need(FSnapIndex)
	return ev.SnapIndex
}

func (ev *Event) snapTerm() int {
	ev.need(FSnapTerm)
	return ev.SnapTerm
}

func (ev *Event) firstIndex() int {
	ev.need(FFirstIndex)
	return ev.FirstIndex
}

func (ev *Event) key() string {
	ev.need(FKey)
	return ev.Key
}

func (ev *Event) value() Scalar {
	ev.need(FValue)
	return ev.Value
}

func (ev *Event) first() int {
	ev.need(FFirst)
	return ev.First
}

func (ev *Event) entries() []Entry {
	ev.need(FEntries)
	return ev.Entries
}

func (ev *Event) from() int {
	ev.need(FFrom)
	return ev.From
}

func (ev *Event) to() int {
	ev.need(FTo)
	return ev.To
}

func (ev *Event) role() string {
	ev.need(FRole)
	return ev.Role
}

func (ev *Event) kind() string {
	ev.need(FKind)
	return ev.Kind
}

func (ev *Event) peer() string {
	ev.need(FPeer)
	return ev.Peer
}

func (ev *Event) src() string {
	ev.need(FSrc)
	return ev.Src
}

func (ev *Event) req() *Req {
	ev.need(FReq)
	return &ev.Req
}

func (ev *Event) resp() *Resp {
	ev.need(FResp)
	return &ev.Resp
}

func (ev *Event) commit() int {
	ev.need(FCommit)
	return ev.Commit
}

func (ev *Event) index() int {
	ev.need(FIndex)
	return ev.Index
}

func (ev *Event) entry() Entry {
	ev.need(FEntry)
	return ev.Entry
}
