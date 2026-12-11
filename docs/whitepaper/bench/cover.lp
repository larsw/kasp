% Minimum vertex cover of a pseudo-random graph built like the one in coloring.lp. The cost is
% a weak constraint instead of #minimize, because DLV2 does not support #minimize.
#const n = 40.
node(1..n).
edge(X,Y) :- node(X), node(Y), X < Y, (X * 7919 + Y * 104729) \ 100 < 5.
{ cover(X) } :- node(X).
:- edge(X,Y), not cover(X), not cover(Y).
:~ cover(X). [1@1,X]
#show cover/1.
