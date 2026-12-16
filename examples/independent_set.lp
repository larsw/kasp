% Maximum independent set: a largest set of nodes with no edge between any two of them.
% Input: node/1 and edge/2.
{ in(X) } :- node(X).
:- edge(X,Y), in(X), in(Y).
#maximize { 1,X : in(X) }.
#show in/1.
