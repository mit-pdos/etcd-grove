//go:build !goose

package check

// (Not translated: recover, fmt and strings. The program a closed theorem is about calls Run, and
// an EvalError there is a panic like any other.)

import (
	"fmt"
	"strconv"
	"strings"
)

// Check is Run with an evaluation error (or a NondetError) reported as an Error verdict
// (streamcheck.py's ERROR), K the event TLC would have been at (Checker.At).
func Check(cfg *Config, evs []*Event) Verdict {
	v, _ := CheckWith(NewChecker(cfg), evs)
	return v
}

// CheckWith is Check on a given checker (e.g. one with KeepNotes), returning it too.
func CheckWith(c *Checker, evs []*Event) (v Verdict, out *Checker) {
	out = c
	defer func() {
		if x := recover(); x != nil {
			switch e := x.(type) {
			case EvalError:
				v = Verdict{Kind: Error, K: c.At, Err: e.What}
			case NondetError:
				v = Verdict{Kind: Error, K: c.At, Err: "nondeterminism: " + e.What}
			default:
				panic(x)
			}
		}
	}()
	for _, ev := range evs {
		c.Next(ev)
		if c.Done {
			break
		}
	}
	return c.End(), c
}

// String is the verdict as streamcheck.py prints it (without the event of a rejection).
func (v Verdict) String() string {
	switch v.Kind {
	case Accepted:
		return fmt.Sprintf("ACCEPTED %d", v.K)
	case Rejected:
		return fmt.Sprintf("REJECTED %d", v.K)
	case Violated:
		return fmt.Sprintf("VIOLATED %d %s", v.K, strings.Join(v.Names, ","))
	}
	return fmt.Sprintf("ERROR at event %d: %s", v.K, v.Err)
}

// ParseCfg reads a RaftBinding*.cfg file's CONSTANTS (Server, Nil, PreVote, Snapshots; Values is
// ignored), as TLC does for the forms those files use.
func ParseCfg(text string) (*Config, error) {
	cfg := &Config{}
	seen := 0
	for _, line := range strings.Split(text, "\n") {
		line = strings.TrimSpace(line)
		name, val, ok := strings.Cut(line, "=")
		if !ok {
			continue
		}
		name, val = strings.TrimSpace(name), strings.TrimSpace(val)
		switch name {
		case "Server":
			val = strings.TrimSuffix(strings.TrimPrefix(val, "{"), "}")
			var ss []string
			for _, x := range strings.Split(val, ",") {
				u, err := strconv.Unquote(strings.TrimSpace(x))
				if err != nil {
					return nil, fmt.Errorf("Server: %v", err)
				}
				ss = append(ss, u)
			}
			cfg.Server = SetOf(ss)
			seen |= 1
		case "Nil":
			u, err := strconv.Unquote(val)
			if err != nil {
				return nil, fmt.Errorf("Nil: %v", err)
			}
			cfg.Nil = u
			seen |= 2
		case "PreVote", "Snapshots":
			if val != "TRUE" && val != "FALSE" {
				return nil, fmt.Errorf("%s: not a boolean", name)
			}
			if name == "PreVote" {
				cfg.PreVote = val == "TRUE"
				seen |= 4
			} else {
				cfg.Snapshots = val == "TRUE"
				seen |= 8
			}
		}
	}
	if seen != 15 {
		return nil, fmt.Errorf("a constant is missing (Server, Nil, PreVote, Snapshots)")
	}
	return cfg, nil
}
