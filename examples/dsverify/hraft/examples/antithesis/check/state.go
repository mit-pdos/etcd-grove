package check

// Config is the model's constants (M 24-28; antithesis-fm/spec/RaftBinding*.cfg): the servers,
// Nil, PreVote and Snapshots. Values = {"v"} is not used by the binding.
type Config struct {
	Server    Set
	Nil       string
	PreVote   bool
	Snapshots bool
}

// NewConfig is the configuration with the given servers (in any order), Nil, PreVote and
// Snapshots.
func NewConfig(servers []string, nilID string, preVote bool, snapshots bool) *Config {
	return &Config{Server: SetOf(servers), Nil: nilID, PreVote: preVote, Snapshots: snapshots}
}

// ConfigByName is the configuration of one of the binding's .cfg files (RaftBinding.cfg,
// RaftBinding5.cfg, RaftBindingNoPV.cfg, RaftBindingNoPV5.cfg: servers raft1..raft3 or raft1..raft5,
// Nil = "", PreVote TRUE but in NoPV, Snapshots TRUE), or nil for another name.
func ConfigByName(name string) *Config {
	three := []string{"raft1", "raft2", "raft3"}
	five := []string{"raft1", "raft2", "raft3", "raft4", "raft5"}
	if name == "RaftBinding.cfg" {
		return NewConfig(three, "", true, true)
	}
	if name == "RaftBinding5.cfg" {
		return NewConfig(five, "", true, true)
	}
	if name == "RaftBindingNoPV.cfg" {
		return NewConfig(three, "", false, true)
	}
	if name == "RaftBindingNoPV5.cfg" {
		return NewConfig(five, "", false, true)
	}
	return nil
}

// Undo is `LastWrite(pre @@ [msgs |-> ..., votes |-> ...])`'s record (B 72-79): the node's durable
// state before its last announced write (Pre), its confirmed, and the facts the write added.
type Undo struct {
	Term      int
	VoteTerm  int
	VoteFor   string
	Keep      int
	Suffix    []Entry
	Confirmed Confirmed
	Snap      []Entry
	Base      int
	Msgs      []Fact
	Votes     []VoteRec
}

// State is a state of the binding (B 10-25 with M 39-62): every variable but commits and applied
// (package comment). Per-server variables are slices indexed like Cfg.Server. A State is never
// written once built.
type State struct {
	Cfg *Config

	// HashicorpRaft's variables.
	CurrentTerm []int
	VoteTerm    []int
	VoteFor     []string
	Log         [][]Entry
	Snap        [][]Entry
	Base        []int
	Role        []string
	CommitIndex []int
	LastApplied []int
	Transfer    []bool
	Confirmed   []Confirmed
	Msgs        []Fact
	Votes       []VoteRec
	Leaders     []LeaderRec
	LedLog      TermLogs

	// RaftBinding's variables.
	I       int
	Ready   Set
	Undo    []*Undo // nil: NoWrite (<<>>); u: LastWrite(u) (<<u>>)
	Done    [][]DoneItem
	Pending []*Fact // nil: <<>>; m: <<m>>
	Chain   []Entry
	TermLen TermInts
	SrvLen  []int
	Viol    Set
	Tn      Set
	Junk    []int
}

// The role names (M 35-37).
const (
	Follower  = "follower"
	Candidate = "candidate"
	Leader    = "leader"
)

// pos is the position of server n in Cfg.Server, -1 if it is not a server. Applying a function on
// Server to a name outside it is an EvalError (idx); EXCEPT at such a name leaves the function
// unchanged, as in TLC.
func (s *State) pos(n string) int {
	for k, x := range s.Cfg.Server {
		if x == n {
			return k
		}
	}
	return -1
}

// idx is pos for an application f[n].
func (s *State) idx(n string) int {
	k := s.pos(n)
	if k < 0 {
		evalError("a function on Server applied to a name that is not a server")
	}
	return k
}

func (s *State) clone() *State {
	c := *s
	return &c
}

func setInt(a []int, k int, v int) []int {
	if k < 0 {
		return a
	}
	out := make([]int, len(a))
	copy(out, a)
	out[k] = v
	return out
}

func setBool(a []bool, k int, v bool) []bool {
	if k < 0 {
		return a
	}
	out := make([]bool, len(a))
	copy(out, a)
	out[k] = v
	return out
}

func setStr(a []string, k int, v string) []string {
	if k < 0 {
		return a
	}
	out := make([]string, len(a))
	copy(out, a)
	out[k] = v
	return out
}

func setLog(a [][]Entry, k int, v []Entry) [][]Entry {
	if k < 0 {
		return a
	}
	out := make([][]Entry, len(a))
	copy(out, a)
	out[k] = v
	return out
}

func setConfirmed(a []Confirmed, k int, v Confirmed) []Confirmed {
	if k < 0 {
		return a
	}
	out := make([]Confirmed, len(a))
	copy(out, a)
	out[k] = v
	return out
}

func setUndo(a []*Undo, k int, v *Undo) []*Undo {
	if k < 0 {
		return a
	}
	out := make([]*Undo, len(a))
	copy(out, a)
	out[k] = v
	return out
}

func setDone(a [][]DoneItem, k int, v []DoneItem) [][]DoneItem {
	if k < 0 {
		return a
	}
	out := make([][]DoneItem, len(a))
	copy(out, a)
	out[k] = v
	return out
}

func setPending(a []*Fact, k int, v *Fact) []*Fact {
	if k < 0 {
		return a
	}
	out := make([]*Fact, len(a))
	copy(out, a)
	out[k] = v
	return out
}

// Init0 is B 715-727 with M 77-95.
func Init0(cfg *Config) *State {
	n := len(cfg.Server)
	s := &State{Cfg: cfg, I: 1}
	s.CurrentTerm = make([]int, n)
	s.VoteTerm = make([]int, n)
	s.VoteFor = make([]string, n)
	s.Log = make([][]Entry, n)
	s.Snap = make([][]Entry, n)
	s.Base = make([]int, n)
	s.Role = make([]string, n)
	s.CommitIndex = make([]int, n)
	s.LastApplied = make([]int, n)
	s.Transfer = make([]bool, n)
	s.Confirmed = make([]Confirmed, n)
	s.Undo = make([]*Undo, n)
	s.Done = make([][]DoneItem, n)
	s.Pending = make([]*Fact, n)
	s.SrvLen = make([]int, n)
	s.Junk = make([]int, n)
	// M 82: bootstrap writes the configuration entry at index 1, term 1.
	boot := []Entry{{Term: 1, Type: "config", Value: cfg.Nil}}
	for k := 0; k < n; k++ {
		s.CurrentTerm[k] = 1
		s.VoteFor[k] = cfg.Nil
		s.Log[k] = boot
		s.Role[k] = Follower
	}
	return s
}
