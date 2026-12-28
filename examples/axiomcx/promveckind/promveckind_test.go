// Package promveckind holds the evidence that a prometheus metric vector's pointer type does not say which metrics the
// vector makes: CounterVec, GaugeVec and HistogramVec have one underlying struct, so Go converts between their pointers.
// Until 2026-12-28 the trust-boundary axioms of WithLabelValues and With accepted a converted vector and claimed that the
// call returns a metric of the method's own kind (notes/axiom-review/prom-vec-kind.md; Contradiction.lean is the triple
// they gave a program that panics). prometheus.vecLabels now has the vector's kind.
//
//	cd examples && GOTOOLCHAIN=go1.27.3 go test ./axiomcx/promveckind/
package promveckind

import (
	"fmt"
	"strings"
	"testing"

	"github.com/prometheus/client_golang/prometheus"
)

// panicOf is the value f panics with, as text; "" if it returns.
func panicOf(f func()) (s string) {
	defer func() {
		if r := recover(); r != nil {
			s = fmt.Sprint(r)
		}
	}()
	f()
	return ""
}

func TestConvertedVectorPanics(t *testing.T) {
	a := []string{"a"}
	hv := prometheus.NewHistogramVec(prometheus.HistogramOpts{Name: "h", Help: "h"}, a)
	gv := prometheus.NewGaugeVec(prometheus.GaugeOpts{Name: "g", Help: "g"}, a)
	cv := prometheus.NewCounterVec(prometheus.CounterOpts{Name: "c", Help: "c"}, a)
	l := prometheus.Labels{"a": "x"}
	for _, c := range []struct {
		name, metric string // metric: the type the vector really makes, which the panic names
		f            func()
	}{
		{"histogram as counter, WithLabelValues", "*prometheus.histogram", func() { (*prometheus.CounterVec)(hv).WithLabelValues("x") }},
		{"histogram as counter, With", "*prometheus.histogram", func() { (*prometheus.CounterVec)(hv).With(l) }},
		{"histogram as gauge, WithLabelValues", "*prometheus.histogram", func() { (*prometheus.GaugeVec)(hv).WithLabelValues("x") }},
		{"histogram as gauge, With", "*prometheus.histogram", func() { (*prometheus.GaugeVec)(hv).With(l) }},
		{"counter as gauge, WithLabelValues", "*prometheus.counter", func() { (*prometheus.GaugeVec)(cv).WithLabelValues("x") }},
		{"counter as histogram, WithLabelValues", "*prometheus.counter", func() { (*prometheus.HistogramVec)(cv).WithLabelValues("x") }},
		{"gauge as histogram, WithLabelValues", "*prometheus.gauge", func() { (*prometheus.HistogramVec)(gv).WithLabelValues("x") }},
	} {
		if p := panicOf(c.f); !strings.Contains(p, c.metric) {
			t.Errorf("%s: panic %q, want one naming %s", c.name, p, c.metric)
		}
	}
}

// A gauge has a counter's methods, so this conversion returns: a *gauge, where the axiom said *counter.
func TestGaugeVectorAsCounterVector(t *testing.T) {
	gv := prometheus.NewGaugeVec(prometheus.GaugeOpts{Name: "g", Help: "g"}, []string{"a"})
	c := (*prometheus.CounterVec)(gv).WithLabelValues("x")
	if got := fmt.Sprintf("%T", c); got != "*prometheus.gauge" {
		t.Errorf("the metric is a %s, want a *prometheus.gauge", got)
	}
	if _, ok := c.(prometheus.ExemplarAdder); ok {
		t.Error("the metric is an ExemplarAdder")
	}
}

// Unconverted, each vector returns its own metric.
func TestOwnKind(t *testing.T) {
	a := []string{"a"}
	for want, m := range map[string]any{
		"*prometheus.counter":   prometheus.NewCounterVec(prometheus.CounterOpts{Name: "c", Help: "c"}, a).WithLabelValues("x"),
		"*prometheus.gauge":     prometheus.NewGaugeVec(prometheus.GaugeOpts{Name: "g", Help: "g"}, a).WithLabelValues("x"),
		"*prometheus.histogram": prometheus.NewHistogramVec(prometheus.HistogramOpts{Name: "h", Help: "h"}, a).WithLabelValues("x"),
	} {
		if got := fmt.Sprintf("%T", m); got != want {
			t.Errorf("the metric is a %s, want a %s", got, want)
		}
	}
}
