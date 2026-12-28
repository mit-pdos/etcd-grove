// Package toycarriers is global-readers' self-test of -carriers: V's address is kept by a flag set, as etcd's main keeps
// rafthttp's timeouts (embed's AddFlags). A Read function holds the flag set or one of its values, and must be reported; a
// Clean one formats other values, which reaches (*flag.durationValue).String in VTA's call graph, and must not be.
package toycarriers

import (
	"errors"
	"flag"
	"fmt"
	"time"
)

var V = 5 * time.Second

var W time.Duration

type config struct {
	fs   *flag.FlagSet
	name string
}

var cfg = &config{fs: flag.NewFlagSet("toy", flag.ContinueOnError)}

var hook = func() string { return cfg.fs.Lookup("v").Value.String() }

// DurationVar's Var calls the value's String: a load.
func ReadSetup() { cfg.fs.DurationVar(&V, "v", time.Second, "") }

// the store, through Set
func ReadParse() error { return cfg.fs.Parse([]string{"-v=2s"}) }

func ReadPrint() { cfg.fs.PrintDefaults() }

// a closure that reads the package variable cfg
func ReadHook() string { return hook() }

// holds the config, though it reads another field: the check is by type
func ReadName() string { return cfg.name }

func ReadGiven(c *config) string { return c.name }

func ReadLookup(name string) *flag.Flag { return cfg.fs.Lookup(name) }

// a store, which counts with -var-stores
func ReadStore() { V = time.Minute }

func CleanFormat() string { return fmt.Sprintf("%v %v %s", time.Second, errors.New("x"), W) }

func CleanStringer(s fmt.Stringer) string { return s.String() }

func CleanErr() error { return fmt.Errorf("wrapped: %w", errors.New("x")) }

func CleanW() time.Duration { return W }
