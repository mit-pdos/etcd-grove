package check

// Kind is the kind of a verdict, as streamcheck.py prints it.
type Kind int

const (
	// Accepted: the stream ended and every event matched (ACCEPTED n).
	Accepted Kind = iota
	// Rejected: no successor takes event K (REJECTED k).
	Rejected
	// Violated: the state after event K breaks an invariant (VIOLATED k names).
	Violated
	// Error: TLC would stop with an evaluation error (ERROR); Check only, Run panics.
	Error
)

// Verdict is the outcome of checking a stream. K is n for Accepted (the number of events), the
// event's index (from 1) otherwise. Names: for Violated, the invariant TLC reports (the first of
// the configuration's INVARIANTS that fails: ElectionSafety, OneVotePerTerm, Safe), and for Safe
// the names in viol (as streamcheck.py prints them, sorted).
type Verdict struct {
	Kind  Kind
	K     int
	Names []string
	Err   string
}

// violated is the invariants of RaftBinding*.cfg (ElectionSafety, M 461; OneVotePerTerm, M 465;
// Safe, B 796 `Safe == viol = {}`) that s breaks, as TLC reports them: the first that fails, or nil.
func violated(s *State) []string {
	if !s.ElectionSafety() {
		return []string{"ElectionSafety"}
	}
	if !s.OneVotePerTerm() {
		return []string{"OneVotePerTerm"}
	}
	if len(s.Viol) != 0 {
		return s.Viol
	}
	return nil
}

// Note is a TraceKit note (TK 51-54 `Note(name, i)`): the step for event I did Name.
type Note struct {
	I    int
	Name string
}

// Checker follows a stream one event at a time, as TLC with TraceKit's StreamEvent: the state
// reached so far (B 793 `TraceSpec`, with GC steps taken whenever due), and the verdict once
// there is one.
type Checker struct {
	State *State
	// Done: a verdict was reached (Rejected or Violated); Verdict holds it.
	Done    bool
	Verdict Verdict
	// GCs counts the GC steps taken (TLC's distinct states are 1 + events taken + GCs).
	GCs int
	// At is the index of the last event TLC would have requested (its .progress file): the event
	// being checked, or the one before it while GC steps are taken.
	At int
	// KeepNotes: record the steps' notes in Notes (as TraceKit.java's TRACE_PROGRESS.notes).
	KeepNotes bool
	Notes     []Note
}

// NewChecker is the checker at Init0. (Init0 breaks no invariant.)
func NewChecker(cfg *Config) *Checker {
	return &Checker{State: Init0(cfg)}
}

// Next takes the next event (event State.I). It panics with an EvalError where TLC would stop
// with one. After a verdict it does nothing.
func (c *Checker) Next(ev *Event) {
	if c.Done {
		return
	}
	s := c.State
	c.At = s.I - 1
	// B 792 `Next0 == GC \/ Step`: GC while due (Step requires its negation, B 766).
	for s.GCDue() {
		s = s.GC()
		c.GCs++
		// A GC state forgets facts and breaks nothing the invariants test; checked as TLC does,
		// at the last event requested (s.I - 1).
		if v := violated(s); v != nil {
			c.State = s
			c.Done = true
			c.Verdict = Verdict{Kind: Violated, K: s.I - 1, Names: v}
			return
		}
	}
	c.At = s.I
	ns, notes, ok := s.Step(ev)
	if !ok {
		c.State = s
		c.Done = true
		c.Verdict = Verdict{Kind: Rejected, K: s.I}
		return
	}
	if c.KeepNotes {
		for _, x := range notes {
			c.Notes = append(c.Notes, Note{I: s.I, Name: x})
		}
	}
	c.State = ns
	if v := violated(ns); v != nil {
		c.Done = true
		c.Verdict = Verdict{Kind: Violated, K: s.I, Names: v}
	}
}

// End is the verdict once the stream has ended (TraceKit's [e |-> "End"]): the one reached, or
// Accepted with the number of events taken.
func (c *Checker) End() Verdict {
	if c.Done {
		return c.Verdict
	}
	// TLC explores Next0 from the last state too: the GC steps due there are taken (and break
	// nothing) before Step finds the end.
	c.At = c.State.I - 1
	for c.State.GCDue() {
		c.State = c.State.GC()
		c.GCs++
		if v := violated(c.State); v != nil {
			c.Done = true
			c.Verdict = Verdict{Kind: Violated, K: c.State.I - 1, Names: v}
			return c.Verdict
		}
	}
	c.At = c.State.I
	return Verdict{Kind: Accepted, K: c.State.I - 1}
}

// Run checks a whole stream. It panics with an EvalError where TLC would stop with an error.
func Run(cfg *Config, evs []*Event) Verdict {
	c := NewChecker(cfg)
	for _, ev := range evs {
		c.Next(ev)
		if c.Done {
			break
		}
	}
	return c.End()
}
