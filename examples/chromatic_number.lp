% Chromatic number: color the graph with as few colors as possible, out of at most k.
% Same input as graph_coloring.instance.lp; the constant k bounds the colors on offer.
#const k = 4.
color(1..k).
1 { paint(N,C) : color(C) } 1 :- node(N).
:- edge(X,Y), paint(X,C), paint(Y,C).
used(C) :- paint(_,C).
#minimize { 1,C : used(C) }.
#show paint/2.
